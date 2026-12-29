-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StripDefect
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}


open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L}

def partnered (d : Dim) {L : ℕ} [NeZero L] (X : Occupation d L) (x : V d L) :=
  (if x ∈ emptySites X then (1:ℝ) else 0) - realProb d X x

lemma partnered_nn (ha : allowed (defects (d := d) X)) (x : V d L) :
    0 ≤ partnered d X x := by
  have hz := positive_law (d := d) (bare_bounded d L) ha false
  refine sub_nonneg.mpr (le_trans ?_ (mean_const _ hz _).le)
  refine mean_mono _ _ (bare_weight_nonnegative _) hz fun π => ?_
  by_cases hx : x ∈ emptySites X
  · rw [ite_eq_left hx,ind]
    split <;> norm_num
  have hb : x ∉ marks (defects (d := d) X) π := by
    rw [marks,extract_holes]
    exact fun h => hx (Finset.mem_sdiff.mp h).1
  simp [ind,hb,hx]

lemma partnered_total (I : SetOfSites d L) (X : Occupation d L) :
    (∑ z ∈ I, partnered d X z) =
      ((emptySites X ∩ I).card:ℝ) - (∑ z ∈ I, realProb d X z) := by
  simp only [partnered,Finset.sum_sub_distrib,Finset.sum_ite_mem,Finset.sum_const,
    nsmul_eq_mul,mul_one,Finset.inter_comm I]

lemma paired_price (ha : allowed (defects (d := d) X)) (I : SetOfSites d L) :
    (∑ z ∈ I, partnered d X z) + ((doublons (d := d) X ∩ I).card:ℝ) ≤
      4 * selected I X := by
  rw [partnered_total]
  exact local_defect ha

lemma double_price (ha : allowed (defects (d := d) X)) (I : SetOfSites d L) :
    ((doublons (d := d) X ∩ I).card:ℝ) ≤ 4 * selected I X :=
  (le_add_of_nonneg_left (Finset.sum_nonneg fun x _ => partnered_nn ha x)).trans
    (paired_price ha I)

theorem double_avg (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (I : SetOfSites d L) :
    expect (localDoublons (d := d) I) ψ ≤ 4 * avg (d := d) ψ (selected I) := by
  let p (X : Occupation d L) := ((doublons (d := d) X ∩ I).card:ℝ)
  have hdiag (X : Occupation d L) : localDoublons (d := d) I ψ X = (p X:ℂ) * ψ X := by
    rw [localDoublons_apply,Finset.inter_comm I]
    simp only [p,Complex.ofReal_natCast]
  rw [Pin.expect_diag hdiag,← avg_times]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hx : ψ X = 0
  · simp [hx]
  rw [mul_comm (p X)]
  exact mul_le_mul_of_nonneg_left
    (double_price (charge_allowed hh (by_contra fun h => hx (hψ X h))).1 I) (sq_nonneg _)

end FromZero.Leaf
