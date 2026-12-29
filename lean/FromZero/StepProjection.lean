-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProjectedPair
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {B X Y S V₀ : Config A} {z : A} {K : ℝ} {t t' : Bool}
    {F G : Pairs A → Pairs A}

lemma addition_rest {dist : A → A → ℝ} {r : ℕ}
    (hb : addition dist r X B) (S : Config A) : addition dist r (X \ S) B :=
  ⟨hb.1.mono_left Finset.sdiff_subset,hb.2⟩

omit [Fintype A] in
lemma remove_before_union (hd : Disjoint S B) (X : Config A) :
    (X ∪ B) \ S = X \ S ∪ B := by
  ext x
  by_cases h : x ∈ B
  · simp [h,Finset.disjoint_right.mp hd h]
  simp [h]

theorem regroup_both {X' Y' : Config A}
    (hf : (matchings X').image F = matchings X)
    (hg : (matchings Y').image G = matchings Y)
    (f : Pairs A → Pairs A → ℝ) :
    (∑ p ∈ matchings X', ∑ q ∈ matchings Y', f p q) =
      ∑ π ∈ matchings X, ∑ τ ∈ matchings Y,
        ∑ p ∈ fiber X' F π, ∑ q ∈ fiber Y' G τ, f p q := by
  rw [regroup hf]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm (s := matchings Y)]
  exact Finset.sum_congr rfl fun p _ => regroup hg (f p)

lemma step_sum (W : Weights A) (X : Config A) (R : Rule A)
    (f : Pairs A → Pairs A → Config A → ℝ) :
    stepMean W X R f =
      ∑ p ∈ matchings (X \ R.S), ∑ q ∈ matchings (X \ R.prior),
        massAt W (X \ R.S) R.a p * massAt W (X \ R.prior) R.b q *
          f p q (grow R.S R.prior p q) := by
  simp only [stepMean,mean_by_mass,Finset.mul_sum,mul_assoc]

def stepPenalty (W : Weights A) (X : Config A) (R : Rule A) (z : A)
    (p q : Pairs A) (T : Config A) :=
  ∑ u ∈ T, (penalty W u z (X \ R.S) p + penalty W u z (X \ R.prior) q)

theorem step_insertion_at (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {dist : A → A → ℝ} {r : ℕ} (hk : 0 < K)
    (hl : ∀ Y, allowed Y → LocalBound W dist r K Y)
    (hb : addition dist r X B) (hz : z ∈ holes B) {R : Rule A} (hr : R.valid X) :
    stepMean W (X ∪ B) R (fun _ _ T => ind (¬Disjoint T B)) ≤
      (K^2)^2 * stepMean W X R (stepPenalty W X R z) := by
  obtain ⟨F,hF⟩ := projection_of_local hw hs hk (hl _ hr.2.2.1) hr.2.2.1
    (addition_rest hb R.S) hz R.a
  obtain ⟨G,hG⟩ := projection_of_local hw hs hk (hl _ hr.2.2.2) hr.2.2.2
    (addition_rest hb R.prior) hz R.b
  have hd := hb.1.mono_left hr.2.1
  rw [step_sum,step_sum,remove_before_union hd,remove_before_union (hd.mono_left hr.1),
    regroup_both hF.1 hG.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun π hπ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun τ hτ => ?_
  rw [← mul_assoc]
  exact projected_pair hw hs (sq_nonneg _) hF hG hd R.prior π hπ τ hτ

end FromZero.Match
