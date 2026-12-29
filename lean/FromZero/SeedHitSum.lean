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

/-! ## Initial hits and hits during the first growth -/

/-- The probability of meeting the addition during growth from a
specified rule on the enlarged configuration. -/
def seedGrowthHit (W : Weights A) (X B : Config A) (R : Rule A) :=
  stepMean W (X ∪ B) R (fun _ _ T => ind (¬Disjoint T B))

/-- Nonnegativity holds even for rules outside the support of the
initial distribution. -/
lemma seedGrowthHit_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) :
    0 ≤ seedGrowthHit W X B R := by
  rw [seedGrowthHit,step_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (massAt_nonneg hw hs _ _ _)
      (massAt_nonneg hw hs _ _ _)) (ind_nonnegative _)

/-- Charge a seed set meeting the addition immediately. For the
remaining seed sets, compare their probabilities with the initial
law on the smaller configuration and retain the conditional growth. -/
lemma meetAfter_le_seedGrowthHit (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed (X ∪ B))
    {K : ℝ} (hu : ∀ T : Config A, T ⊆ X →
      startProb W (X ∪ B) T ≤ K * startProb W X T) :
    meetAfter W (X ∪ B) B ≤
      startMean W (X ∪ B) (fun _ S => ind (¬Disjoint S B)) +
        K * initialCost W X (seedGrowthHit W X B) := by
  let g (S : Config A) := seedGrowthHit W X B (firstRule S)
  have he (S : Config A) :
      future W (X ∪ B) (fun T => ind (¬Disjoint T B)) 1 (firstRule S) = g S := by
    simp only [future,Rule.next,ite_true,Bool.false_eq_true,ite_false,
      add_self_div_two,g,seedGrowthHit]
  calc
    _ ≤ startMean W (X ∪ B) (fun _ S =>
        ind (¬Disjoint S B) + (if S ⊆ X then g S else 0)) := by
      rw [meetAfter,started_config_eq_future_one hw hs ha
        (fun T => ind (¬Disjoint T B))]
      apply start_rule_mono hw hs ha
      intro S hS
      by_cases hx : S ⊆ X
      · rw [ite_eq_left hx,he]
        exact le_add_of_nonneg_left (ind_nonnegative _)
      have hsub : S ⊆ X ∪ B := hS.2.1
      have hh : ¬Disjoint S B := by
        intro hd
        apply hx
        intro u hu
        exact (Finset.mem_union.mp (hsub hu)).resolve_right
          (Finset.disjoint_left.mp hd hu)
      have hhit : ind (¬Disjoint S B) = 1 := by simp [ind,hh]
      rw [ite_eq_right hx,add_zero,hhit]
      exact (future_unit hw hs hS 1 (fun T => ind (¬Disjoint T B))
        (fun _ _ => by unfold ind; split <;> simp)).2
    _ ≤ _ := by
      rw [start_add,initialCost]
      refine add_le_add le_rfl ?_
      rw [← startProb_sum W (X ∪ B),
        ← sum_trim (show X ⊆ X ∪ B from Finset.subset_union_left)
          (startProb W (X ∪ B)) g,
        ← startProb_sum W X,Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      rw [← mul_assoc K]
      exact mul_le_mul_of_nonneg_right (hu S (Finset.mem_powerset.mp hS))
        (seedGrowthHit_nonneg (X := X) (B := B) (R := firstRule S) hw hs)

/-! ## Summation over admissible additions -/

/-- Average the growth part of the insertion bound over the original
seed law. Both successor rules have the grown set as their current set. -/
lemma seedGrowthHit_sum (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hi : InsertBound W dist r C X) :
    (∑ B ∈ Finset.univ.filter (addition dist r X),
      initialCost W X (seedGrowthHit W X B)) ≤
        C * initialCost W X (nextMean W X (fun S => S.S.card)) := by
  let Bs := Finset.univ.filter (addition dist r X)
  let f (B S : Config A) := seedGrowthHit W X B (firstRule S)
  unfold initialCost
  calc
    _ = startMean W X (fun _ S => ∑ B ∈ Bs, f B S) := by
      simpa only [Bs,f,mul_one] using start_dot W X Bs f (fun _ => 1)
    _ ≤ _ := by
      rw [← start_linear]
      apply start_rule_mono hw hs ha
      intro S hS
      simp only [nextMean,Rule.next,ite_true,Bool.false_eq_true,
        ite_false,add_self_div_two]
      exact hi.1 (firstRule S) hS

/-- The total first-growth hit probability in Proposition 4.1.
The comparison coefficient for seed sets avoiding the addition is
supplied independently of the insertion bound. -/
theorem seedHit_sum (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    (hi : InsertBound W dist r C X)
    {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ B, addition dist r X B → ∀ T : Config A, T ⊆ X →
      startProb W (X ∪ B) T ≤ K * startProb W X T) :
    (∑ B ∈ Finset.univ.filter (addition dist r X), meetAfter W (X ∪ B) B) ≤
      C * (∑ x, W.seed.base x) + C * startMean W X (fun _ T => (doubles T).card) +
      C * count W X (fun x => W.seed.single x + W.seed.base x) +
      K * C * initialCost W X (nextMean W X (fun S => S.S.card)) := by
  calc
    _ ≤ ∑ B ∈ Finset.univ.filter (addition dist r X),
        (startMean W (X ∪ B) (fun _ S => ind (¬Disjoint S B)) +
          K * initialCost W X (seedGrowthHit W X B)) := by
      refine Finset.sum_le_sum fun B hB => ?_
      have hb := (Finset.mem_filter.mp hB).2
      exact meetAfter_le_seedGrowthHit hw hs
        (allowed_union ha hb.1 hb.2.2.1) (hu B hb)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc K C]
      exact add_le_add hi.2
        (mul_le_mul_of_nonneg_left (seedGrowthHit_sum hw hs ha hi) hk)

end Match

end FromZero
