-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DiscountCover
public import FromZero.StepProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A]

/-! ## The first growth and the stopping law -/

/-- For an observable of the grown configuration, conditioning the
original matching on its seeds gives the first horizon of the rule. -/
lemma started_config_eq_future_one {W : Weights A} (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) (g : Config A → ℝ) :
    started W X (fun _ _ T => g T) =
      startMean W X (fun _ S => future W X g 1 (firstRule S)) := by
  let f (S : Config A) (π : Pairs A) :=
    mean W X false fun τ => g (grow S ∅ π τ)
  have he (S : Config A) :
      future W X g 1 (firstRule S) = mean W (X \ S) true (f S) := by
    simp only [future,stepMean,firstRule,Finset.sdiff_empty,Rule.next,f,
      ite_true,Bool.false_eq_true,ite_false,add_self_div_two]
  simp_rw [he]
  exact startMean_rest W hw hs ha f

/-- The first growth occurs with weight one quarter in the stopping
series. All other horizons contribute nonnegative terms. -/
lemma quarter_started_doubles_le_stopped {W : Weights A}
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {X : Config A} (ha : allowed X) :
    (1/4:ℝ) * started W X (fun _ _ T => (doubles T).card) ≤
      stopped W X := by
  rw [started_config_eq_future_one hw hs ha (fun T => (doubles T).card)]
  have hsum := stopped_summable W hw hs ha
  have hn := startMean_doubles_nonneg W hw hs ha
  have hle := hsum.le_tsum 1 (fun j _ => mul_nonneg (by positivity)
    (hn.trans (startMean_future_doubles_bounds W hw hs ha j).1))
  unfold stopped
  convert hle using 2
  norm_num

/-! ## Total initial penalty -/

/-- Only the hole tag contributes the single-seed fee. Summing over
both tags therefore gives exactly one copy of the weighted mark count. -/
lemma sum_penaltyStart_eq (W : Weights A) (X : Config A) (κ : ℝ) :
    (∑ u : Defect A, penaltyStart W X κ u) =
      (∑ u : Defect A, startActive W X u) +
        κ^2 * count W X W.seed.single := by
  unfold penaltyStart startActive
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool,count,Finset.mul_sum]
  simp [mul_assoc]

/-- Three possible touched defects per first-growth doublon and the
quarter weight of that horizon give the coefficient twelve. -/
theorem penalty_total {W : Weights A} (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) (κ : ℝ) :
    (∑ u : Defect A, penaltyStart W X κ u) ≤
      12 * stopped W X + κ^2 * count W X W.seed.single := by
  rw [sum_penaltyStart_eq]
  refine add_le_add ((startActive_total hw hs ha).trans ?_) le_rfl
  linarith only [quarter_started_doubles_le_stopped hw hs ha]

/-! ## Total discounted removal cost -/

/-- A finite sum of discounted costs can be taken inside the initial
expectation and the discount. Convergence is needed only at valid
first rules. -/
lemma initialCost_discount_sum {W : Weights A} (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X)
    {ι : Type} (I : Finset ι) (f : ι → Rule A → ℝ) :
    (∑ i ∈ I, initialCost W X (discount W X (f i))) =
      initialCost W X (discount W X (fun R => ∑ i ∈ I, f i R)) := by
  let b (i : ι) (S : Config A) := discount W X (f i) (firstRule S)
  unfold initialCost
  calc
    _ = startMean W X (fun _ S => ∑ i ∈ I, b i S) := by
      simpa only [b,mul_one] using start_dot W X I b (fun _ => 1)
    _ = startMean W X (fun _ S =>
          discount W X (fun R => ∑ i ∈ I, f i R) (firstRule S)) := by
      apply le_antisymm
      · exact start_rule_mono hw hs ha fun _ hS =>
          (discount_sum hw hs hS I f).le
      exact start_rule_mono hw hs ha fun _ hS =>
        (discount_sum hw hs hS I f).ge

/-- The site indicators sum to the doublon count at each rule.
The stopping distribution supplies the additional factor of one half. -/
theorem removed_total {W : Weights A} (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) :
    (∑ x : A, initialCost W X (discount W X (fun R => ind (x ∈ doubles R.S)))) =
      2 * stopped W X := by
  have h (R : Rule A) :
      (∑ x : A, ind (x ∈ doubles R.S)) = ((doubles R.S).card : ℝ) := by
    calc
      _ = ∑ x ∈ doubles R.S, ind (x ∈ doubles R.S) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun _ _ hx => ite_eq_right hx)
      _ = ∑ _x ∈ doubles R.S, (1 : ℝ) :=
        Finset.sum_congr rfl fun _ hx => ite_eq_left hx
      _ = _ := by simp
  rw [initialCost_discount_sum hw hs ha Finset.univ
    (fun (x : A) R => ind (x ∈ doubles R.S))]
  simp_rw [h]
  exact startMean_discount_doubles hw hs ha

end Match

end FromZero
