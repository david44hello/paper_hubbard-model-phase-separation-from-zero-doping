-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProof
public import FromZero.InsertProof
public import FromZero.DiscountCover
public import FromZero.SeedUnhit
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {X B : Config A} {R : Rule A}
    {dist : A → A → ℝ} {r : ℕ} {C : ℝ}

/-! ## Prescribed pairs in both matchings -/

/-- Probability that the matching contains all the prescribed pairs. -/
def prescribedProb (W : Weights A) (X : Config A) (t : Bool) (β : Pairs A) :=
  mean W X t (fun π => ind (β ⊆ π))

lemma prescribedProb_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (t : Bool) (β : Pairs A) :
    prescribedProb W X t β ∈ Set.Icc (0:ℝ) 1 := by
  unfold prescribedProb
  apply mean_mem_Icc_valid W hw hs ha t
  intro π _
  unfold ind
  split <;> simp

/-- If the growth avoids the added defects, all prescribed pairs
that occur in a matching belong to its outer part. -/
lemma subset_outerPart_of_disjoint {T : Config A} {β : Pairs A}
    (hd : Disjoint T B) (hv : Valid B β) (π : Pairs A) :
    β ⊆ outerPart T π ↔ β ⊆ π := by
  constructor
  · intro h p hp
    exact (Finset.mem_filter.mp (h hp)).1
  intro h p hp
  exact Finset.mem_filter.mpr
    ⟨h hp,Finset.disjoint_right.mp hd (cluster_pair_ends hv hp).1⟩

/-- Conditional on a fixed growth disjoint from B, the two tests
for containing the prescribed matching on B factor into the two
fresh matching probabilities on the complement of the growth. -/
theorem step_prescribed_fresh (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (hr : R.valid X)
    {T : Config A} {β : Pairs A} (hd : Disjoint T B) (hv : Valid B β) :
    stepMean W X R (fun π τ U =>
      ind (β ⊆ π) * (ind (β ⊆ τ) * ind (U = T))) =
      prescribedProb W (X \ T) R.a β *
        (prescribedProb W (X \ T) R.b β * stepProb W X R T) := by
  let f : Config A → Pairs A → Pairs A → Pairs A → ℝ :=
    fun U τ _ ρ => ind (β ⊆ ρ) * (ind (β ⊆ τ) * ind (U = T))
  let g : Config A → Pairs A → Pairs A → Pairs A → ℝ :=
    fun U _ _ ρ => ind (β ⊆ ρ) * ind (U = T)
  have ho := subset_outerPart_of_disjoint hd hv
  calc
    _ = stepMean W X R (fun π τ U =>
        f U τ (innerPart U π) (outerPart U π)) := by
      apply congrArg (stepMean W X R)
      funext π τ U
      by_cases he : U = T
      · subst U
        simp only [f,ho]
      simp [f,ind,he]
    _ = prescribedProb W (X \ T) R.a β *
        stepMean W X R (fun π τ U =>
          g U π (innerPart U τ) (outerPart U τ)) := by
      rw [fresh_left hw hs hr f,← step_factor]
      apply congrArg (stepMean W X R)
      funext π τ U
      dsimp only [f,g]
      rw [mean_push]
      by_cases he : U = T
      · subst U
        simp only [ho,prescribedProb]
      simp [ind,he]
    _ = _ := by
      rw [fresh_right hw hs hr g]
      refine congrArg (prescribedProb W (X \ T) R.a β * ·) ?_
      rw [stepProb,← step_factor]
      apply congrArg (stepMean W X R)
      funext π τ U
      dsimp only [g]
      rw [mean_push]
      by_cases he : U = T
      · subst U
        rfl
      simp [ind,he]

/-- Conditioning on the prescribed pairs adjoins them to a matching
drawn from the original configuration. The test may depend on the
entire extended matching. -/
lemma mean_prescribed_union (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card)
    {β : Pairs A} (hv : Valid B β) (t : Bool) (f : Pairs A → ℝ) :
    mean W (X ∪ B) t (fun π => ind (β ⊆ π) * f π) =
      prescribedProb W (X ∪ B) t β *
        mean W X t (fun π => f (β ∪ π)) := by
  unfold prescribedProb
  rw [← conditioned_extension W hw hs ha hd hb hv t (fun π => f (β ∪ π))]
  apply congrArg (mean W (X ∪ B) t)
  funext π
  by_cases h : β ⊆ π
  · simp only [Finset.union_sdiff_of_subset h]
  simp [ind,h]

/-- Conditioning both matchings on the same prescribed pairs
recovers the original growth law. The two prefactors are the
extension probabilities before the growth is observed. -/
theorem step_prescribed_added (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (hr : R.valid X) (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card)
    {β : Pairs A} (hv : Valid B β) (T : Config A) :
    stepMean W (X ∪ B) R (fun π τ U =>
      ind (β ⊆ π) * (ind (β ⊆ τ) * ind (U = T))) =
      prescribedProb W ((X ∪ B) \ R.S) R.a β *
        (prescribedProb W ((X ∪ B) \ R.prior) R.b β *
          stepProb W X R T) := by
  have hdS := hd.mono_left hr.2.1
  unfold stepProb stepMean
  rw [remove_before_union hdS,remove_before_union (hdS.mono_left hr.1)]
  simp_rw [mean_pull]
  rw [mean_prescribed_union hw hs hr.2.2.1
    (hd.mono_left Finset.sdiff_subset) hb hv R.a]
  refine congrArg (prescribedProb W ((X \ R.S) ∪ B) R.a β * ·) ?_
  rw [← mean_pull]
  refine mean_congr_valid W _ _ fun π hπ => ?_
  rw [mean_prescribed_union hw hs hr.2.2.2
    (hd.mono_left Finset.sdiff_subset) hb hv R.b]
  refine congrArg (prescribedProb W ((X \ R.prior) ∪ B) R.b β * ·) ?_
  refine mean_congr_valid W _ _ fun τ hτ => ?_
  exact congrArg (fun U => ind (U = T)) (grow_with_extra hr hd hπ hτ hv)

/-- The joint probability of a specified growth and the presence
of the prescribed pairs in both matchings is bounded by the
original probability of that growth. -/
lemma step_prescribed_added_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (hr : R.valid X) (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card)
    {β : Pairs A} (hv : Valid B β) (T : Config A) :
    stepMean W (X ∪ B) R (fun π τ U =>
      ind (β ⊆ π) * (ind (β ⊆ τ) * ind (U = T))) ≤
      stepProb W X R T := by
  have hr' := rule_added hr hd hb
  have hp := prescribedProb_unit hw hs hr'.2.2.1 R.a β
  have hq := prescribedProb_unit hw hs hr'.2.2.2 R.b β
  have ht := stepProb_nonneg hw hs hr T
  rw [step_prescribed_added hw hs hr hd hb hv T]
  exact (mul_le_of_le_one_left (mul_nonneg hq.1 ht) hp.2).trans
    (mul_le_of_le_one_left ht hq.2)

/-! ## Growth avoiding a balanced addition -/

/-- Proposition 4.1. For a growth contained in the original
configuration, each fresh matching contributes at most one
factor of the local comparison constant. -/
theorem step_unhit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hc : 0 < C)
    (hl : ∀ Y, allowed Y → LocalBound W dist r C Y) (hb : addition dist r X B)
    (hr : R.valid X) (T : Config A) (ht : T ⊆ X) :
    stepProb W (X ∪ B) R T ≤ C^2 * stepProb W X R T := by
  have hr' := rule_added hr hb.1 hb.2.2.1
  by_cases hzero : stepProb W (X ∪ B) R T = 0
  · rw [hzero]
    exact mul_nonneg (sq_nonneg _) (stepProb_nonneg hw hs hr T)
  have hd := hb.1.mono_left ht
  have ha' : allowed ((X ∪ B) \ T) :=
    (stepProb_next_valid hw hs hr' hzero false).2.2.1
  rw [remove_before_union hd] at ha'
  have ha : allowed (X \ T) :=
    (allowed_union_balanced_iff (hb.1.mono_left Finset.sdiff_subset) hb.2.2.1).mp ha'
  obtain ⟨β,hβ⟩ := exists_matching (X := B) hb.2.2.1.symm.le
  have hv : Valid B β := (Finset.mem_filter.mp hβ).2
  have hp (t : Bool) :
      1/C ≤ prescribedProb W ((X ∪ B) \ T) t β := by
    rw [remove_before_union hd]
    exact ((((hl _ ha).2 B (addition_rest hb T)).2 t).2 β hβ).1
  have hj := step_prescribed_added_le hw hs hr hb.1 hb.2.2.1 hv T
  rw [step_prescribed_fresh hw hs hr' hd hv,← mul_assoc] at hj
  have h₀ : 0 ≤ 1/C := (div_pos zero_lt_one hc).le
  have hboth := mul_le_mul (hp R.a) (hp R.b) h₀ (h₀.trans (hp R.a))
  rw [mul_comm (C^2),← div_le_iff₀ (pow_pos hc 2)]
  calc
    _ = (1/C)^2 * stepProb W (X ∪ B) R T := by
      rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul]
    _ ≤ _ := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_right hboth
        (stepProb_nonneg hw hs hr' T)).trans hj

end Match

end FromZero
