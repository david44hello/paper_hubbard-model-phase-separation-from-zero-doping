-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BoundSetup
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
    {X Y : Occupation d L} {M K : ℝ}

/-- Sum a squared oscillation estimate over a family with a uniform
site norm bound. Only nonzero terms require a local estimate. -/
lemma osc_sum_le_of_site_bound (A : Family d L) (F : SetOfSites d L → ℝ)
    (p : V d L → ℝ) (hp : ∀ x, 0 ≤ p x) {B : ℝ}
    (hw : ∀ x : V d L, (∑ Q : SetOfSites d L,
      if x ∈ Q then onorm (d := d) (A Q) else 0) ≤ B)
    (hb : ∀ Q : SetOfSites d L, A Q ≠ 0 → F Q ^ 2 ≤ 4 * ∑ x ∈ Q, p x) :
    (∑ Q : SetOfSites d L, onorm (d := d) (A Q) * F Q ^ 2) ≤
      4 * (B * (∑ x, p x)) := by
  have hsite : (∑ Q : SetOfSites d L, onorm (d := d) (A Q) * ∑ x ∈ Q, p x) ≤
      B * (∑ x, p x) := by
    calc
      _ = ∑ Q : SetOfSites d L, ∑ x : V d L,
          (if x ∈ Q then onorm (d := d) (A Q) else 0) * p x := by
        refine Finset.sum_congr rfl fun Q _ => ?_
        have he : Finset.univ.filter (· ∈ Q) = Q := by
          ext x
          simp
        simp only [ite_mul,zero_mul,← Finset.sum_filter,he,Finset.mul_sum]
      _ ≤ _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hw x) (hp x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsite (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Q _ => ?_
  by_cases h0 : A Q = 0
  · simp [h0,onorm]
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (hb Q h0) (onorm_nonneg (d := d) (A Q))

/-- The perturbation contribution to Lemma 5.2. The short family uses
the restricted oscillation. The additional cost of the unrestricted
oscillation retains the full tail factor `ε * exchangeJ U`. -/
theorem osc_total {β : Occupation d L → ℝ} {a e : V d L → ℝ}
    (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hz : Z.good U C₀ ε r) (ha : ∀ y, 0 ≤ a y) (he : ∀ y, 0 ≤ e y)
    (h : ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q →
      restrictedOsc (d := d) β X Q ^ 2 ≤ 4 * ∑ y ∈ Q, a y ∧
      Osc (d := d) β X Q ^ 2 ≤ 4 * ∑ y ∈ Q, (a y + e y)) :
    2 * (∑ S, (onorm (d := d) (Z.short S) * restrictedOsc (d := d) β X S ^ 2 +
      onorm (d := d) (Z.tail S) * Osc (d := d) β X S ^ 2)) ≤
      8 * (((Circuit.shortSupportCap d : ℝ)*C₀ + 1) * (∑ x, a x) +
        ε * exchangeJ U * (∑ x, e x)) := by
  obtain ⟨hl,_,_,ht,_,_,hs,hrange,hw⟩ := hz
  have hu' : 0 < U := by linarith only [hu]
  have hj : exchangeJ U ≤ 1 := (div_le_one hu').mpr hu
  have hsup (Q : SetOfSites d L) (hn : Z.short Q ≠ 0) :
      Perturbation.Supported (d := d) 3 Q :=
    ⟨le_of_not_gt (fun hk => hn ((hs Q).1 hk)),(hl Q).1 hn⟩
  have hweight : weight 0 Z.short ≤ (Circuit.shortSupportCap d : ℝ) * C₀ := by
    refine Circuit.short_weight_le hc.le hsup ?_
    intro Q
    exact (hs Q).2.1.trans (mul_le_of_le_one_right hc.le hj)
  have hshort :
      (∑ S, onorm (d := d) (Z.short S) * restrictedOsc (d := d) β X S ^ 2) ≤
        4 * ((Circuit.shortSupportCap d : ℝ) * C₀ * (∑ x, a x)) := by
    refine osc_sum_le_of_site_bound Z.short (restrictedOsc (d := d) β X) a ha ?_ ?_
    · intro x
      simpa only [zero_mul,Real.exp_zero,one_mul] using weight_at hweight x
    · intro Q hn
      have hQ := hsup Q hn
      exact (h Q ⟨hQ.1.trans hr,hQ.2⟩).1
  have htail :
      (∑ S, onorm (d := d) (Z.tail S) * Osc (d := d) β X S ^ 2) ≤
        4 * (ε * exchangeJ U * (∑ x, (a x + e x))) := by
    refine osc_sum_le_of_site_bound Z.tail (Osc (d := d) β X)
      (fun x => a x + e x) (fun x => add_nonneg (ha x) (he x)) hw ?_
    intro Q hn
    have hQ : Perturbation.Supported (d := d) r Q :=
      ⟨le_of_not_gt (fun hk => hn (hrange Q hk)),(ht Q).1 hn⟩
    exact (h Q hQ).2
  have hεJ : ε * exchangeJ U ≤ 1 :=
    (mul_le_of_le_one_right hε.1 hj).trans hε.2
  have hA : 0 ≤ ∑ x, a x := Finset.sum_nonneg fun x _ => ha x
  rw [Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add hshort htail)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_add,← mul_assoc,show (2:ℝ) * 4 = 8 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.sum_add_distrib,mul_add,add_mul,one_mul,add_assoc]
  exact add_le_add le_rfl
    (add_le_add (mul_le_of_le_one_left hA hεJ) le_rfl)

end FromZero.Record
