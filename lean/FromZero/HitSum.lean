-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProof
public import FromZero.InsertProof
public import FromZero.DiscountCover
public import FromZero.TailHoles
public import FromZero.ChargeTotals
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

/-! ## One-step and two-step hits of an addition -/

def growthHit (W : Weights A) (X B : Config A) (R : Rule A) :=
  stepMean W (X ∪ B) R (fun _ _ T => ind (¬ Disjoint T B))

def twiceHit (W : Weights A) (X B : Config A) (R : Rule A) :=
  twoStep W (X ∪ B) R (fun _ _ _ _ T => ind (¬ Disjoint T B))

/-- Nonnegativity holds even for successor rules outside the support
of the first growth. -/
lemma growthHit_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (X B : Config A) (R : Rule A) :
    0 ≤ growthHit W X B R := by
  rw [growthHit,step_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (massAt_nonneg hw hs _ _ _)
      (massAt_nonneg hw hs _ _ _)) (ind_nonnegative _)

lemma growthHit_le_one (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid (X ∪ B)) :
    growthHit W X B R ≤ 1 := by
  rw [growthHit,← step_const hw hs hr 1]
  apply step_mono hw hs hr
  intro π _ τ _
  unfold ind
  split <;> simp

/-- The first insertion estimate expressed as a successor expectation.
Both choices of successor have the same grown configuration. -/
lemma growthHit_sum (hi : InsertBound W dist r C X) (hr : R.valid X) :
    (∑ B ∈ Finset.univ.filter (addition dist r X), growthHit W X B R) ≤
      C * nextMean W X (fun S => S.S.card) R := by
  simp only [nextMean,Rule.next,ite_true,Bool.false_eq_true,
    ite_false,add_self_div_two]
  exact hi.1 R hr

/-- Charge a first-growth hit directly. On a miss the grown set lies
in X, so the probability comparison transfers the conditional
second-growth hit to the original step distribution. -/
lemma twiceHit_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hb : addition dist r X B) {K : ℝ}
    (hu : ∀ T : Config A, T ⊆ X →
      stepProb W (X ∪ B) R T ≤ K * stepProb W X R T)
    (hr : R.valid X) :
    twiceHit W X B R ≤ growthHit W X B R +
      K * nextMean W X (growthHit W X B) R := by
  have hr' := rule_added hr hb.1 hb.2.2.1
  let g := coin (growthHit W X B) R
  change stepMean W (X ∪ B) R (fun _ _ T => g T) ≤
    stepMean W (X ∪ B) R (fun _ _ T => ind (¬ Disjoint T B)) +
      K * stepMean W X R (fun _ _ T => g T)
  rw [← step_prob_sum hw hs hr' g,
    ← step_prob_sum hw hs hr' (fun T => ind (¬ Disjoint T B)),
    ← step_prob_sum hw hs hr g,
    sum_trim (show X ⊆ X ∪ B from Finset.subset_union_left)
      (stepProb W X R) g,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases ht : T ⊆ X
  · have hd : Disjoint T B := hb.1.mono_left ht
    have hz : ind (¬ Disjoint T B) = 0 := by simp [ind,hd]
    have hg : 0 ≤ g T := by
      unfold g coin
      exact div_nonneg (add_nonneg (growthHit_nonneg hw hs X B _)
        (growthHit_nonneg hw hs X B _)) (by norm_num)
    rw [ite_eq_left ht,hz,mul_zero,zero_add,← mul_assoc K]
    exact mul_le_mul_of_nonneg_right (hu T ht) hg
  have hh : ¬ Disjoint T B := by
    intro hd
    apply ht
    intro u hu
    exact (Finset.mem_union.mp (Finset.mem_powerset.mp hT hu)).resolve_right
      (Finset.disjoint_left.mp hd hu)
  simp only [ite_eq_right ht,mul_zero,add_zero,ind,ite_eq_left hh,mul_one]
  by_cases hp : stepProb W (X ∪ B) R T = 0
  · simp [hp]
  have h (i : Bool) : growthHit W X B (R.next T i) ≤ 1 :=
    growthHit_le_one hw hs (stepProb_next_valid hw hs hr' hp i)
  refine mul_le_of_le_one_right (stepProb_nonneg hw hs hr' T) ?_
  unfold g coin
  exact (div_le_div_of_nonneg_right (add_le_add (h true) (h false))
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

/-- Total two-step hit estimate for Proposition 4.1.
The insertion estimate applies at the current rule and again at
every valid successor. The probability comparison is needed only
for first-growth configurations contained in X. -/
theorem twiceHit_sum (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (_ha : allowed X)
    (hi : InsertBound W dist r C X)
    {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ B, addition dist r X B → ∀ T : Config A, T ⊆ X →
      stepProb W (X ∪ B) R T ≤ K * stepProb W X R T)
    (hr : R.valid X) :
    (∑ B ∈ Finset.univ.filter (addition dist r X), twiceHit W X B R) ≤
      C * nextMean W X (fun S => S.S.card) R +
      K * C * nextMean W X (nextMean W X (fun S => S.S.card)) R := by
  let Bs := Finset.univ.filter (addition dist r X)
  calc
    _ ≤ ∑ B ∈ Bs, (growthHit W X B R +
        K * nextMean W X (growthHit W X B) R) := by
      refine Finset.sum_le_sum fun B hB => ?_
      have hb := (Finset.mem_filter.mp hB).2
      exact twiceHit_le hw hs hb (hu B hb) hr
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,
        nextMean_sum W X R Bs (growthHit W X)]
      refine add_le_add (growthHit_sum hi hr) ?_
      rw [mul_assoc K C,← nextMean_factor W X R C]
      refine mul_le_mul_of_nonneg_left ?_ hk
      apply nextMean_mono hw hs hr
      intro S hS
      exact growthHit_sum hi hS

end Match

end FromZero
