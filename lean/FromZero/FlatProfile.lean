-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstComponent
public import FromZero.PairMotion
public import FromZero.Prescribed
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

section

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

omit [Fintype A] [DecidableEq A] in
/-- For single seeds, a multiplicative comparison in both directions
gives the relative oscillation bound at the first endpoint. -/
lemma singles_good_of_ratio {n : ℕ} {s : A → ℝ}
    (hs : ∀ x, s x ∈ Set.Icc (0:ℝ) (1/2))
    (hκ : κ ∈ Set.Icc (0:ℝ) 1)
    (hsymm : ∀ x y, dist x y = dist y x)
    (hnear : ∀ x y, dist x y ≤ r → s y ≤ (1+κ) * s x)
    (hfar : ∀ x y, s y ≤ C * (1+dist x y)^(2*n+2) * s x) :
    (singles s).good n r dist C κ := by
  have hinc (x y : A) (hxy : dist x y ≤ r) :
      s y - s x ≤ κ * s x := by
    rw [sub_le_iff_le_add']
    simpa only [add_mul,one_mul] using hnear x y hxy
  refine ⟨singles_bounded hs,hκ,?_,hfar,?_,?_,?_⟩
  · intro x y hxy
    change |s x - s y| ≤ κ * s x
    rcases le_total (s x) (s y) with h | h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hinc x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hinc y x ((hsymm y x).le.trans hxy)).trans
        (mul_le_mul_of_nonneg_left h hκ.1)
  · simp [singles]
  · simp [Seeds.base,singles]
  · simp [Seeds.base,singles]

end

/-! ## Power estimates for the decay profile -/

/-- A linear upper bound on the increment of a natural power on
the unit interval, including exponent zero. -/
private lemma flatProfile_pow_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (p : ℕ) :
    (1+t)^p ≤ 1 + (2:ℝ)^p * t := by
  induction p with
  | zero =>
    simp only [pow_zero,one_mul]
    exact le_add_of_nonneg_right ht
  | succ p ih =>
    have hp : (1+t)^p ≤ (2:ℝ)^p :=
      pow_le_pow_left₀ (by positivity) (by linarith only [ht']) p
    calc
      (1+t)^(p+1) = (1+t)^p + (1+t)^p * t := by
        rw [pow_succ,mul_add,mul_one]
      _ ≤ 1 + (2:ℝ)^p * t + (2:ℝ)^p * t :=
        add_le_add ih (mul_le_mul_of_nonneg_right hp ht)
      _ = 1 + (2:ℝ)^(p+1) * t := by
        rw [pow_succ]
        ring

/-- An additive displacement of the distance variable gives a
multiplicative comparison of the inverse powers. -/
private lemma flatProfile_inv_pow_le {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : a ≤ b+t) (p : ℕ) :
    ((1+b)^p)⁻¹ ≤ (1+t)^p * ((1+a)^p)⁻¹ := by
  have hbase : 1+a ≤ (1+t)*(1+b) := by
    rw [add_mul,one_mul,mul_add,mul_one]
    linarith only [h,mul_nonneg ht hb]
  have ha' : 0 < (1+a)^p := by positivity
  have hb' : 0 < (1+b)^p := by positivity
  rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,
    div_le_div_iff₀ hb' ha',one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase p

section

open FromZero.Labels (decay)
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- Every decay profile takes values in the unit interval.
The empty set gives the zero profile. -/
lemma decay_mem_Icc (B : SetOfSites d L) (p : ℕ) (x : V d L) :
    decay G B p x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨decay_nonnegative G B p x,?_⟩
  unfold decay
  split
  · exact inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  · exact zero_le_one

/-- The triangle inequality for distance to a set gives a comparison
at the actual displacement divided by the base side. -/
lemma decay_le_distance_mul (B : SetOfSites d L) (p : ℕ)
    (x y : V d L) :
    decay G B p y ≤
      (1 + distance (d := d) x y / G.q)^p * decay G B p x := by
  by_cases hB : B.Nonempty
  · simp only [decay,ite_eq_left hB]
    refine flatProfile_inv_pow_le (by positivity) (by positivity)
      (div_nonneg (distance_nonneg (d := d) x y) (Nat.cast_nonneg _)) ?_ p
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine le_trans ?_
      (add_le_add le_rfl (torusMaxDist_le_distance (d := d) x y))
    exact_mod_cast Whitney.torusDist_le_add_torusMaxDist (d := d) B x y
  · simp [decay,hB]

/-- Global comparison with coefficient one at every admissible
exponent. This estimate is independent of the base side. -/
lemma decay_long_range (B : SetOfSites d L) {p : ℕ}
    (hp : p ≤ 2*d.toNat+2) (x y : V d L) :
    decay G B p y ≤
      (1 + distance (d := d) x y)^(2*d.toNat+2) * decay G B p x := by
  have hq : (1:ℝ) ≤ G.q := by
    exact_mod_cast G.grid.positive
  have hd := distance_nonneg (d := d) x y
  have hd₁ : 1 ≤ 1 + distance (d := d) x y :=
    le_add_of_nonneg_right hd
  refine (decay_le_distance_mul G B p x y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (decay_nonnegative G B p x)
  calc
    _ ≤ (1 + distance (d := d) x y)^p :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (div_le_self hd hq)) p
    _ ≤ _ := pow_le_pow_right₀ hd₁ hp

/-- At distances at most `r`, the relative increase is bounded by
`2^p * r / q` whenever `r ≤ q`. -/
lemma decay_near (B : SetOfSites d L) (p r : ℕ)
    (hr : (r:ℝ) ≤ G.q) {x y : V d L}
    (hxy : distance (d := d) x y ≤ r) :
    decay G B p y ≤
      (1 + (2:ℝ)^p * (r:ℝ) / G.q) * decay G B p x := by
  have hq : (0:ℝ) < G.q := Nat.cast_pos.mpr G.grid.positive
  have ht : (r:ℝ) / G.q ≤ 1 := (div_le_one hq).mpr hr
  have hd := distance_nonneg (d := d) x y
  refine (decay_le_distance_mul G B p x y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (decay_nonnegative G B p x)
  calc
    _ ≤ (1 + (r:ℝ) / G.q)^p :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (div_le_div_of_nonneg_right hxy hq.le)) p
    _ ≤ 1 + (2:ℝ)^p * ((r:ℝ) / G.q) :=
      flatProfile_pow_le (by positivity) ht p
    _ = _ := by rw [mul_div_assoc]

/-- A sufficient explicit threshold for the single seeds associated
with one decay profile. -/
theorem decay_good_of_le (B : SetOfSites d L) {p r : ℕ} {C : ℝ}
    (hp : p ≤ 2*d.toNat+2) (hC : 1 ≤ C)
    (hr : (2:ℝ)^p * (r:ℝ) ≤ C) (hq : C ≤ (G.q:ℝ)) :
    (singles (fun x => decay G B p x / 4)).good d.toNat r
      (distance (d := d)) C (C/G.q) := by
  have hq₀ : (0:ℝ) < G.q := zero_lt_one.trans_le (hC.trans hq)
  have hκ : C/G.q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (zero_le_one.trans hC) hq₀.le,(div_le_one hq₀).mpr hq⟩
  have hr₁ : (r:ℝ) ≤ (2:ℝ)^p * (r:ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg r) (one_le_pow₀ (by norm_num))
  have hrq := hr₁.trans (hr.trans hq)
  have hscale (x y : V d L) (w : ℝ)
      (h : decay G B p y ≤ w * decay G B p x) :
      decay G B p y / 4 ≤ w * (decay G B p x / 4) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (by norm_num)
  refine singles_good_of_ratio ?_ hκ
    (distance_comm (d := d) (L := L)) ?_ ?_
  · intro x
    obtain ⟨hx,hx'⟩ := decay_mem_Icc G B p x
    refine ⟨div_nonneg hx (by norm_num),?_⟩
    exact (div_le_div_of_nonneg_right hx'
      (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)
  · intro x y hxy
    refine hscale x y _ ((decay_near G B p r hrq hxy).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_right hr hq₀.le))
      (decay_nonnegative G B p x)
  · intro x y
    refine hscale x y _ ((decay_long_range G B hp x y).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (decay_nonnegative G B p x)
    have hd := distance_nonneg (d := d) x y
    exact le_mul_of_one_le_left (by positivity) hC

end

/-- Uniform regularity of the single seeds for Lemma 5.2 and
Proposition 5.3. The constant `max 1 (2^(2*d.toNat+2) * r)` works
simultaneously for all torus sizes, layouts, sets and admissible
exponents, including exponent zero. -/
theorem decay_regular (d : Dim) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∀ [NeZero L],
      ∀ G : Layout d L, C ≤ (G.q:ℝ) →
      ∀ B : SetOfSites d L, ∀ p : ℕ, p ≤ 2*d.toNat+2 →
      (singles (fun x => FromZero.Labels.decay G B p x / 4)).good d.toNat r
        (distance (d := d)) C (C/G.q) := by
  let C := max (1:ℝ) ((2:ℝ)^(2*d.toNat+2) * (r:ℝ))
  have hC : 1 ≤ C := le_max_left _ _
  have hr : (2:ℝ)^(2*d.toNat+2) * (r:ℝ) ≤ C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro L inst G hq B p hp
  refine decay_good_of_le G B hp hC ?_ hq
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp)
    (Nat.cast_nonneg r)).trans hr

end FromZero.Match
