-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RealHoles
public import FromZero.Split
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L) {U b c₅ : ℝ} {s : G.Record}
  {X : Occupation d L}

lemma base_zero (a : V d L) : G.baseSet 0 a = {a} := by
  rw [Layout.baseSet,G.base,gridBox]
  have he : Phys.latBox (0 : Fin d.toNat → ℤ) (fun _ => 1) = {0} := by
    ext v
    rw [Finset.mem_singleton,mem_latBox_zero]
    constructor
    · intro hv
      funext i
      have := hv i
      simp only [Pi.zero_apply]
      omega
    · rintro rfl i
      simp
  rw [he,Finset.image_singleton]
  congr 1
  funext i
  simp [stepBy]

lemma base_profile (a : V d L) : G.χsq 0 a = fun x => G.grid.χ a x ^ 2 := by
  funext x
  simp [Layout.χsq,base_zero]

lemma factor_ne_zero (hs : amp G U b c₅ s X ≠ 0) {i : ℕ} (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) :
    factor G U b c₅ i a X (G.tag s i a) ≠ 0 := by
  intro hz
  apply hs
  unfold amp
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (G.k+1))) ?_
  exact Finset.prod_eq_zero ha (by simpa [Layout.tag,hi] using hz)

lemma in_cells (P : Mark → Prop) (a : V d L) : a ∈ cells G s P ↔
    a ∈ G.centers 0 ∧ P (G.tag s 0 a) := by
  rw [cells, Finset.mem_filter]

lemma void_count (hs : amp G U b c₅ s X ≠ 0)
    {a : V d L} (ha : a ∈ voids G s) : n G X 0 a ≤ 1/16 := by
  obtain ⟨hc,hm⟩ := (in_cells G (s := s) (· = .negative) _).mp ha
  have he := factor_ne_zero G hs (Nat.zero_le _) hc
  change G.tag s 0 a = .negative at hm
  by_contra! hh
  have ht : ramp (32 * n G X 0 a - 1) = Real.pi/2 := by
    unfold ramp
    rw [min_eq_left ((show 1 ≤ 32 * n G X 0 a - 1 by linarith).trans (le_max_right _ _)),
      mul_one]
  simp [factor,hm,ht] at he

def voidSites (s : G.Record) := (voids G s).biUnion (cube G.q)

lemma void_mark (hs : amp G U b c₅ s X ≠ 0)
    {x : V d L} (hx : x ∈ voidSites G s) :
    markProb (bare (d := d)) (defects (d := d) X) x ≤ 1/2 := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  have hz := ((in_cells G (s := s) (· = .negative) _).mp ha).1
  have hc : a ∈ corners d L G.q := by simpa [Layout.centers,Layout.sideAt,G.base] using hz
  have hn := void_count G hs ha
  rw [n,base_profile] at hn
  exact on_void G.grid hc hn hx

lemma void_seed (hu : 0 < U) {x : V d L} (hx : x ∈ voidSites G s) :
    (G.scale U 0 ^ (d.toNat+2))⁻¹ ≤ seed G U b c₅ s x := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hc,hm⟩ := (in_cells G (s := s) (· = .negative) _).mp ha
  have hn : a ∈ N G s := (in_cells G (s := s) fine _).mpr ⟨hc,.inr (.inr (.inr hm))⟩
  have hin : x ∈ (N G s).biUnion (cube G.q) := Finset.mem_biUnion.mpr ⟨a,hn,hx⟩
  have hdec : decay G ((N G s).biUnion (cube G.q)) (d.toNat+2) x = 1 := by
    simp [decay,show ((N G s).biUnion (cube G.q)).Nonempty from ⟨x,hin⟩,Whitney.torusDist_eq_zero_of_mem hin]
  rw [seed,hdec,one_div]
  refine le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => ?_))
  split
  · exact le_rfl
  have hv : 0 ≤ G.scale U i := div_nonneg (Nat.cast_nonneg _)
    (HubbardSurface.polaronR_pos d hu).le
  refine mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hv _))
    (add_nonneg ?_ (sq_nonneg _))) (decay_nonnegative G _ _ _)
  unfold ind
  split <;> simp

theorem void_total (hu : 0 < U) (hs : amp G U b c₅ s X ≠ 0)
    (ha : allowed (defects (d := d) X)) :
    (∑ x ∈ voidSites G s, markProb (bare (d := d)) (defects (d := d) X) x) ≤
      2 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c₅ s X := by
  let W := bare (d := d) (L := L)
  let D := defects (d := d) X
  let v := voidSites G s
  let g := fun x => if x ∈ v then (1:ℝ) else 0
  let K := G.scale U 0 ^ (d.toNat+2)
  have hK : 0 < K := pow_pos (div_pos (Nat.cast_pos.mpr
    (show 0 < G.sideAt 0 by simpa [Layout.sideAt,G.base] using G.grid.positive))
      (HubbardSurface.polaronR_pos d hu)) _
  have hw (π : Pairs (V d L)) : 0 ≤ weight W D false π :=
    (weight_pos W (kernel_pos (n := d.toNat) (dist := distance (d := d))
       fun _ _ => Real.sqrt_nonneg _) (bare_bounded d L) _ _ _).le
  have hz : 0 < partition W D false := positive_law (d := d) (bare_bounded d L) ha _
  have hm := split_cost W D hw hz g (by intro x; dsimp [g]; split <;> norm_num)
    (by
      intro x hx
      have hx' : x ∈ v := by by_contra hn; simp [g,hn] at hx
      exact void_mark G hs hx')
  have hsmall (x : V d L) : g x ≤ K * seed G U b c₅ s x := by
    by_cases hx : x ∈ v
    · rw [show g x = 1 by simp [g,hx]]
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ hK).mp (void_seed G hu hx)
    · simpa [g,hx] using mul_nonneg hK.le (seed_nonnegative G hu b c₅ s x)
  have hj : pathCost W D g ≤ K * pathCost W D (seed G U b c₅ s) := by
    unfold pathCost two
    rw [← mean_mul]
    apply mean_mono W D hw hz
    intro π
    rw [← mean_mul]
    apply mean_mono W D hw hz
    intro τ
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsmall x) (Nat.cast_nonneg _)
  rw [mul_assoc]
  have hleft : count W D g = ∑ x ∈ v, markProb W D x := by simp [count,g]
  rw [hleft] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hj (by norm_num))

end FromZero
