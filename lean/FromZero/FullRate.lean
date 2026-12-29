-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ExpenseRules
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

/-- Summing the two species over a set of sites recovers its phase price. -/
lemma rate_sums (W : Weights A) (κ : ℝ) (X : Config A) (Q : Finset A)
    (I : Option (Rule A)) :
    (∑ x ∈ Q, rate W κ X I x) = priceAt W κ X Q I := by
  unfold rate priceAt onSites
  rw [Finset.sum_add_distrib,Finset.sum_product,Fintype.sum_bool,add_comm]

omit [DecidableEq A] in
/-- Both species together enumerate the full defect space. -/
lemma sum_site_tags (g : Defect A → ℝ) :
    (∑ x : A, (g (false,x) + g (true,x))) =
      ∑ u : Defect A, g u := by
  rw [Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]

/-- The total site cost splits into the initial penalty and the
discounted activity of all defects. -/
lemma sum_rateCost_eq (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (κ : ℝ) :
    (∑ x, rateCost W X (rate W κ X) x) =
      (∑ u : Defect A, penaltyStart W X κ u) +
        ∑ u : Defect A, expense W X (fun R => active W X R u) := by
  unfold rateCost
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_site_tags (penaltyStart W X κ)) ?_
  rw [← sum_site_tags (fun u => expense W X (fun R => active W X R u))]
  exact Finset.sum_congr rfl fun x _ =>
    expense_add hw hs ha (fun R => active W X R (false,x))
      (fun R => active W X R (true,x))

/-- Total rate bound for Proposition 4.1. The initial penalty contributes
twelve copies of the stopping cost and the discounted activity forty.
The single-seed charge occurs only in the initial penalty. -/
theorem rate_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (κ : ℝ) :
    (∑ x, rateCost W X (rate W κ X) x) ≤ 52 * baseBudget W κ X := by
  rw [sum_rateCost_eq hw hs ha κ]
  unfold expense initialCost baseBudget
  refine (add_le_add (penalty_total hw hs ha κ)
    (startMean_discount_active_total hw hs ha)).trans ?_
  linarith only [mul_nonneg (sq_nonneg κ) (count_single_nonneg hw hs X)]

end FromZero.Match
