-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GeometricPart
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}

/-- The full angle vanishes throughout the interval from one to two,
at every level and independently of the steepness. -/
private lemma angle_zero_between_one_and_two {v : ℝ} (hb : 0 < b)
    (h₁ : 1 ≤ v) (h₂ : v ≤ 2) :
    G.angle U b c j false v = 0 := by
  have hm (i : ℕ) : 0 ≤ Layout.margin b i := by
    have hp := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) (n := i)
    unfold Layout.margin
    exact mul_nonneg (by linarith only [hp]) hb.le
  have hp : 0 ≤ Layout.prior b j := by
    unfold Layout.prior
    split
    · exact (half_pos hb).le
    · exact hm _
  have hmid : 0 ≤ Layout.mid b j := by
    unfold Layout.mid
    exact div_nonneg (add_nonneg hp (hm j)) (by norm_num)
  have hg : 0 ≤ Layout.gap b j / 12 := by
    unfold Layout.gap
    positivity
  let t := max (1 - Layout.mid b j - v) (v - 2 - Layout.mid b j)
  have ht : t ≤ 0 := max_le (by linarith only [h₁,hmid])
    (by linarith only [h₂,hmid])
  change (if t ≤ Layout.gap b j / 12 then _ else _) = _
  rw [ite_eq_left (ht.trans hg)]
  change G.noise U b c j * (max 0 t / (Layout.gap b j / 12)) = 0
  rw [max_eq_left ht,zero_div,mul_zero]

/-- A short displacement across the sharp thin/high cut has vanishing
incoming sine amplitude at the first endpoint. -/
lemma sharp_split (G : Layout d L) (U b c : ℝ) (j : ℕ)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) {v v' : ℝ} (h : |v'-v| ≤ 1/8) :
    (v < 3/2 ↔ v' < 3/2) ∨ Real.sin (G.angle U b c j false v) = 0 ∨
      Real.sin (G.angle U b c j false v') = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases lt_or_ge v 1 with h₁|h₁
  · left
    exact iff_of_true (by linarith only [h₁]) (by linarith only [h₁,hu])
  rcases lt_or_ge 2 v with h₂|h₂
  · left
    exact iff_of_false (by linarith only [h₂]) (by linarith only [h₂,hl])
  refine Or.inr (Or.inl ?_)
  rw [angle_zero_between_one_and_two hb.1 h₁ h₂,Real.sin_zero]

/-- Clipping to the unit interval is nonexpanding. The factor `π/2`
in the label ramp gives a squared Lipschitz constant at most four. -/
private lemma ramp_sub_sq (s t : ℝ) :
    (ramp s - ramp t)^2 ≤ 4 * (t-s)^2 := by
  have hc : |min 1 (max 0 s) - min 1 (max 0 t)| ≤ |s-t| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self,abs_zero]
      exact abs_nonneg _
    · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ le_rfl)
      rw [sub_self,abs_zero]
      exact abs_nonneg _
  have hp : Real.pi/2 ≤ 2 := by linarith only [Real.pi_lt_four]
  unfold ramp
  rw [← mul_sub,mul_pow]
  calc
    _ ≤ (2:ℝ)^2 * (s-t)^2 :=
      mul_le_mul (pow_le_pow_left₀ (half_pos Real.pi_pos).le hp 2)
        (sq_le_sq.mpr hc) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

/-- Two arguments on the same plateau give identical label angles. -/
private lemma ramp_eq_of_saturated {s t : ℝ}
    (h : (s ≤ 0 ∧ t ≤ 0) ∨ (1 ≤ s ∧ 1 ≤ t)) :
    ramp s = ramp t := by
  unfold ramp
  rcases h with ⟨hs,ht⟩|⟨hs,ht⟩
  · rw [max_eq_left hs,max_eq_left ht]
  · rw [min_eq_left (hs.trans (le_max_right _ _)),
      min_eq_left (ht.trans (le_max_right _ _))]

/-- The mixed angle changes only in the enlarged transition interval
at the first endpoint. -/
lemma ramp_mixed {v v' b : ℝ} (hb : 0 < b) (h : |v'-v| ≤ b/80) :
    (ramp (8*v/b - 1) - ramp (8*v'/b - 1))^2 ≤
      if b/9 ≤ v ∧ v ≤ b then (16/b)^2 * (v'-v)^2 else 0 := by
  by_cases hv : b/9 ≤ v ∧ v ≤ b
  · rw [ite_eq_left hv]
    calc
      _ ≤ 4 * ((8*v'/b - 1) - (8*v/b - 1))^2 := ramp_sub_sq _ _
      _ = _ := by
        simp only [div_eq_mul_inv]
        ring
  rw [ite_eq_right hv]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have he : ramp (8*v/b - 1) = ramp (8*v'/b - 1) := by
    apply ramp_eq_of_saturated
    rcases lt_or_ge v (b/9) with h₁|h₁
    · left
      constructor <;> rw [sub_nonpos,div_le_iff₀ hb] <;>
        linarith only [hb,h₁,hu]
    · have h₂ : b < v := lt_of_not_ge (fun h' => hv ⟨h₁,h'⟩)
      right
      constructor <;> rw [le_sub_iff_add_le,le_div_iff₀ hb] <;>
        linarith only [hb,h₂,hl]
  simp [he]

/-- The occupied angle charges the small displacement term only in
the enlarged transition interval. The additive error is unrestricted.
When it dominates the small term, the global Lipschitz estimate suffices. -/
lemma ramp_occupied {v v' m a : ℝ} (h : (v'-v)^2 ≤ m + a) (ha : 0 ≤ a)
    (hm : 0 ≤ m) (hsmall : m ≤ (1/1000)^2) :
    (ramp (32*v - 1) - ramp (32*v' - 1))^2 ≤
      8192 * ((if 1/40 ≤ v ∧ v ≤ 1/15 then m else 0) + a) := by
  have hLip : (ramp (32*v - 1) - ramp (32*v' - 1))^2 ≤
      4096 * (m+a) := by
    calc
      _ ≤ 4 * ((32*v' - 1) - (32*v - 1))^2 := ramp_sub_sq _ _
      _ = 4096 * (v'-v)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  by_cases hv : 1/40 ≤ v ∧ v ≤ 1/15
  · rw [ite_eq_left hv]
    linarith only [hLip,hm,ha]
  rw [ite_eq_right hv,zero_add]
  rcases le_or_gt m a with hma|hma
  · linarith only [hLip,hma]
  have hd : |v'-v| ≤ 1/500 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [sq_abs]
    linarith only [h,hma,hsmall]
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  have he : ramp (32*v - 1) = ramp (32*v' - 1) := by
    apply ramp_eq_of_saturated
    rcases lt_or_ge v (1/40) with h₁|h₁
    · left
      constructor <;> linarith only [h₁,hu]
    · have h₂ : 1/15 < v := lt_of_not_ge (fun h' => hv ⟨h₁,h'⟩)
      right
      constructor <;> linarith only [h₂,hl]
  rw [he,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by norm_num) ha

end FromZero.Record
