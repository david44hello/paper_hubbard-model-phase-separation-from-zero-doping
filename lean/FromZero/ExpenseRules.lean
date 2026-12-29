-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SiteRates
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

/-! ## Discounted expenses in Proposition 4.1 -/

/-- Nonnegativity on valid rules suffices for nonnegative expense. -/
lemma expense_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) {a : Rule A → ℝ} (hn : ∀ R, R.valid X → 0 ≤ a R) :
    0 ≤ expense W X a := by
  unfold expense initialCost
  rw [← startMean_const W (partition_pos W hw hs ha false) 0]
  apply start_rule_mono hw hs ha
  intro S hS
  exact discount_nonnegative hw hs hS hn

/-- Additivity of the discount on valid first rules passes to the
initial expectation. -/
lemma expense_add (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (a b : Rule A → ℝ) :
    expense W X (fun R => a R + b R) = expense W X a + expense W X b := by
  unfold expense initialCost
  rw [← start_add W X (fun S => discount W X a (firstRule S))
    (fun S => discount W X b (firstRule S))]
  apply le_antisymm
  · exact start_rule_mono hw hs ha fun _ hS =>
      (discount_add hw hs hS a b).le
  exact start_rule_mono hw hs ha fun _ hS =>
    (discount_add hw hs hS a b).ge

lemma expense_scale (W : Weights A) (X : Config A) (c : ℝ) (a : Rule A → ℝ) :
    expense W X (fun R => c * a R) = c * expense W X a := by
  unfold expense initialCost
  rw [← start_linear W X (fun S => discount W X a (firstRule S)) c]
  exact congrArg (startMean W X) (funext fun _ => funext fun S =>
    discount_factor W X (firstRule S) c a)

/-- A finite sum of site costs commutes with the discounted expense. -/
lemma expense_sum (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (Q : Finset A) (a : A → Rule A → ℝ) :
    expense W X (fun R => ∑ x ∈ Q, a x R) =
      ∑ x ∈ Q, expense W X (a x) :=
  (initialCost_discount_sum hw hs ha Q a).symm

/-! ## Site bills -/

/-- Each site pays for its discounted doublon indicator and its
initial and subsequent rates. -/
def bill (W : Weights A) (X : Config A) (K : ℝ)
    (a : Option (Rule A) → A → ℝ) (x : A) :=
  expense W X (fun R => ind (x ∈ doubles R.S)) + 8*K * rateCost W X a x

/-- Summing the site bills covers the initial rate with coefficient
eight and the discounted rate with coefficient four, together with
the full discounted doublon contribution. -/
theorem bill_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hk : 0 ≤ K) (Q : Finset A)
    (a : Option (Rule A) → A → ℝ) (hn : ∀ I x, 0 ≤ a I x) :
    8 * (K * ∑ x ∈ Q, a none x) + expense W X (fun R =>
      (∑ x ∈ Q, ind (x ∈ doubles R.S)) + 4 * (K * ∑ x ∈ Q, a (some R) x)) ≤
    ∑ x ∈ Q, bill W X K a x := by
  have hcost : 0 ≤ expense W X (fun R => ∑ x ∈ Q, a (some R) x) :=
    expense_nonneg hw hs ha fun R _ =>
      Finset.sum_nonneg fun x _ => hn (some R) x
  unfold bill rateCost
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← expense_sum hw hs ha Q (fun x R => ind (x ∈ doubles R.S)),
    ← expense_sum hw hs ha Q (fun x R => a (some R) x),
    expense_add hw hs ha,expense_scale W X 4,expense_scale W X K]
  linarith only [mul_nonneg hk hcost]

end FromZero.Match
