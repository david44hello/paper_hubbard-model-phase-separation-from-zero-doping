-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Price
public import WeakExchange.GridBuild
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {U S : ℝ}

lemma radius_large (d : Dim) :
    ∀ᶠ U : ℝ in atTop, 1 ≤ polaronR d U := by
  filter_upwards [eventually_ge_atTop (4:ℝ)] with U hu
  have hp : 0 < U := by linarith
  have hj : exchangeJ U ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  unfold polaronR
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos (by norm_num) hp) hj
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

lemma round_side {R : ℝ} (hr : 1 ≤ R) (hs : 1 ≤ S) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ)/R ∈ Set.Icc S (S+1) := by
  have hp := zero_lt_one.trans_le hr
  have ht := zero_lt_one.trans_le hs
  refine ⟨⌈S*R⌉₊, Nat.ceil_pos.mpr (by positivity),
    (le_div_iff₀ hp).mpr (Nat.le_ceil _), (div_le_iff₀ hp).mpr ?_⟩
  linarith only [hr,Nat.ceil_lt_add_one (show 0 ≤ S*R by positivity)]

def tower (s : ℝ) : ℕ → ℕ
  | 0 => 1
  | i+1 => tower s i * ⌈((tower s i:ℝ)*s)^9⌉₊

lemma tower_pos {s : ℝ} (hs : 0 < s) (i : ℕ) : 0 < tower s i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [tower]
    exact Nat.mul_pos ih (Nat.ceil_pos.mpr (by positivity))

lemma tower_growth {s : ℝ} (hs : 2 ≤ s) (i : ℕ) :
    ((tower s i:ℝ)*s)^10 ≤ (tower s (i+1):ℝ)*s ∧
    (tower s (i+1):ℝ)*s ≤ ((tower s i:ℝ)*s)^100 := by
  have hp : 0 < s := by linarith
  have ht : 1 ≤ (tower s i:ℝ) := by exact_mod_cast tower_pos hp i
  let x := (tower s i:ℝ)*s
  have hx : 2 ≤ x := hs.trans (le_mul_of_one_le_left hp.le ht)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  rw [tower, Nat.cast_mul,mul_right_comm]
  change x^10 ≤ x * (⌈x^9⌉₊:ℝ) ∧ x * (⌈x^9⌉₊:ℝ) ≤ x^100
  constructor
  · rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hx0
  · have hu : (⌈x^9⌉₊:ℝ) ≤ x^10 := by
      have h9 : 1 ≤ x^9 := one_le_pow₀ hx1
      have hm := mul_le_mul_of_nonneg_right hx (pow_nonneg hx0 9)
      rw [pow_succ' x 9]
      linarith only [hm,h9,Nat.ceil_lt_add_one (pow_nonneg hx0 9)]
    exact (mul_le_mul_of_nonneg_left hu hx0).trans
      ((pow_succ' x 10).symm.le.trans (pow_le_pow_right₀ hx1 (by norm_num)))

lemma tower_lower {s : ℝ} (hs : 2 ≤ s) (i : ℕ) :
    s^(10^i : ℕ) ≤ (tower s i:ℝ)*s := by
  induction i with
  | zero => simp [tower]
  | succ i ih =>
    rw [pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (by linarith : 0 ≤ s) _) ih 10).trans
      (tower_growth hs i).1

/-- The explicit smooth partition of the lattice, with enough room for
the outer face estimate on every level. -/
def Prescribed {L : ℕ} [NeZero L] (G : Layout d L) :=
  G.grid.χ = gridCutoff d L G.q ∧ 2 * G.q ≤ L ∧ 4 * G.sideAt G.k ∣ L

/-- Round the base side before choosing the depth. Every subsequent side
is an integer multiple of its predecessor in lattice units. -/
theorem compatible_grid {M : ℕ} (hm : 20 ≤ M) (hs : 4*((M:ℝ)+4) ≤ S)
    (hr : 1 ≤ polaronR d U) :
    ∃ s ∈ Set.Icc S (S+1), ∃ ℓ : ℕ → ℝ,
      (∀ k, s^(10^k : ℕ) ≤ ℓ k) ∧ ∀ k, ∃ P : ℕ, 0 < P ∧
      ∀ L : ℕ, ∀ [NeZero L], P ∣ L →
      ∃ G : Layout d L, rangeOf G M k U S ∧ Prescribed G ∧ G.scale U 0 = s ∧ G.scale U k = ℓ k := by
  have hS : 2 ≤ S := by linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨q,hq,hbase⟩ := round_side hr (show 1 ≤ S by linarith)
  let s := (q : ℝ) / polaronR d U
  have hs' : 2 ≤ s := hS.trans hbase.1
  have hp : 0 < s := by linarith
  let ℓ := fun k => (tower s k:ℝ)*s
  refine ⟨s,hbase,ℓ,tower_lower hs',fun k =>
    ⟨4*(tower s k*q),Nat.mul_pos (by decide) (Nat.mul_pos (tower_pos hp k) hq),?_⟩⟩
  intro L inst hd
  have hd' := (dvd_mul_left (tower s k*q) 4).trans hd
  have hqL := (dvd_mul_left q _).trans hd'
  have h2 : 2*q ≤ L := by
    have h4 := Nat.le_of_dvd (NeZero.pos _) hd
    have hq' := Nat.le_mul_of_pos_left q (tower_pos hp k)
    omega
  let grid := symGrid d L q hqL h2
  let _ : Encodable (ℕ × V d L) := Encodable.ofCountable _
  let G : Layout d L :=
    { q := q, k := k, M := M, mult := tower s, base := rfl
      nested := fun i => by rw [tower]; exact dvd_mul_right _ _
      positive := tower_pos hp, fits := hd', grid := grid
      order := Encodable.encode, ordered := Encodable.encode_injective }
  have he (i : ℕ) : G.scale U i = ℓ i := by
    change ((tower s i * q : ℕ) : ℝ) / polaronR d U = _
    rw [Nat.cast_mul,mul_div_assoc]
  have h0 : G.scale U 0 = s := by rw [he]; simp [ℓ,tower]
  refine ⟨G,⟨⟨(dvd_mul_right 4 _).trans hd,?_,hm,?_,?_⟩,rfl,rfl,h0.symm ▸ hbase⟩,
    ⟨rfl,h2,hd⟩,h0,he k⟩
  · intro i _
    rw [he,he]
    exact tower_growth hs' i
  · rw [h0]; linarith
  · intro _
    rw [h0,he]
    have hl : s^10 ≤ ℓ 1 := by simpa [ℓ,tower] using (tower_growth hs' 0).1
    refine le_trans ?_ hl
    have h1 : 1 ≤ s := by linarith
    have ht : 4*((M:ℝ)+4) ≤ s := hs.trans hbase.1
    exact (mul_le_mul_of_nonneg_right ht hp.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num))

end FromZero
