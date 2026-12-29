-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerCost
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}


/-- Removing charge at sites in S can only change observables meeting S.
The family can be either the short or the tail interaction. -/
lemma change_family (hl : Local F)
    (hw : ∀ x : V d L, (∑ B : SetOfSites d L, if x ∈ B then onorm (d := d) (F B)
      else 0) ≤ C) (θ : V d L → ℝ) (A S : SetOfSites d L) (f : Ensemble d L) :
    (∑ B ∈ A.powerset, (Join.run θ f S.toList).avg (F B)) -
      (∑ B ∈ A.powerset, f.avg (F B)) ≤ 2 * (C * S.card) := by
  let w (B : SetOfSites d L) := if Disjoint B S then 0 else onorm (d := d) (F B)
  have hw' : (∑ B ∈ A.powerset, w B) ≤ C * S.card :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A.powerset)
      (fun B _ _ => by unfold w; split; exact le_rfl; exact onorm_nonneg _)).trans
      (touch_sum S _ C (fun _ => onorm_nonneg _) (fun x _ => hw x))
  apply le_trans _ (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 2))
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  dsimp only [w]
  split
  · rename_i hd
    rw [Join.run_outside _ _ _ (hl B).2.1 (fun x hx hb =>
      Finset.disjoint_left.mp hd hb (Finset.mem_toList.mp hx)),sub_self,mul_zero]
  linarith only [(abs_le.mp (avg_abs (Join.run θ f S.toList) (F B))).2,
    (abs_le.mp (avg_abs f (F B))).1]

theorem change_terms (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C)
    (θ : V d L → ℝ) (A S : SetOfSites d L) (f : Ensemble d L) :
    (∑ B ∈ A.powerset, termPrice Z U (Join.run θ f S.toList) B) ≤
      (∑ B ∈ A.powerset, termPrice Z U f B) +
        2 * (localRate d C + ε) * regionVol (d := d) U S := by
  have h₁ := change_family hz.1 (short_at hz hu hc) θ A S f
  have h₂ := change_family hz.2.2.2.1 (C := ε * exchangeJ U) hz.2.2.2.2.2.2.2.2 θ A S f
  have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg (polaronR d U))
  simp only [termPrice,← Finset.mul_sum,Finset.sum_add_distrib,regionVol,
    ← Join.scaled_volume d hu (S.card:ℝ)]
  linarith only [h]

end FromZero.Patch
