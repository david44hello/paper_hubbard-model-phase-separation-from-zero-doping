-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SiteBill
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

/-- The same choice of rates works for both orders of a local edit.
The more expensive rates are absent for edits preserving the number
of doublons in the support. -/
theorem Tracks.exit_bill (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hd : ∀ a b, dist a b = dist b a)
    (hc : 0 < C) (hl : ∀ X, allowed X → StepBound W dist r κ C X)
    (hk : 1 ≤ K) (h : Transfers W dist r κ K)
    (hf : Tracks Q B dist r X Y j f) (hj : j ≤ 2*r)
    (ha : allowed X)
    (hb : B = ∅ ∨ addition dist r X B) (hy : Disjoint Y B)
    (hq : ∀ u ∈ B, u.2 ∈ Q) {q : Bool} (he : q = true → B = ∅) :
    let l := affLoss Finset.univ (removeProb W X) (removeProb W (Y ∪ B))
    let D := 2 * routeFactor K C r
    l ≤ supportBill W dist r κ D X Q q ∧ l ≤ supportBill W dist r κ D (Y ∪ B) Q q := by
  have hY := hf.allowed_iff.mpr ha
  have hE := allowed_union hY hy (by
    rcases hb with h₀|h₁
    · simp [h₀,holes,doubles]
    exact h₁.2.2.1)
  have hD := (routeFactor_pos hk hc r).le
  obtain ⟨h₁,h₂⟩ := hf.exit_cost hw hs hD ha hE (mixed_nonneg hw hs ha dist r κ q)
    (mixed_nonneg hw hs hE dist r κ q)
    (fun _ hi => hf.price_uniform hw hs hd hc hl hk h hj ha hi hb hy hq he)
  exact ⟨h₁.trans (fee_le_bill hw hs ha hD dist r κ q Q),
    h₂.trans (fee_le_bill hw hs hE hD dist r κ q Q)⟩

lemma fixedBill_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hk : 0 ≤ K) (κ : ℝ) (x : A) : 0 ≤ fixedBill W κ K X x :=
  add_nonneg (expense_nonneg hw hs ha (fun _ _ => ind_nonnegative _))
    (mul_nonneg (show 0 ≤ 8*K by positivity)
      (add_nonneg (rate_nonneg hw hs ha κ none x)
        (expense_nonneg hw hs ha (fun _ _ => rate_nonneg hw hs ha κ _ x))))

lemma extraBill_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hk : 0 ≤ K) (dist : A → A → ℝ) (r : ℕ) (x : A) :
    0 ≤ extraBill W dist r K X x :=
  mul_nonneg (show 0 ≤ 8*K by positivity)
    (add_nonneg (extraRate_nonneg hw hs ha dist r none x)
      (expense_nonneg hw hs ha (fun _ _ => extraRate_nonneg hw hs ha dist r _ x)))

lemma fixed_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hk : 0 ≤ K) (κ : ℝ) :
    ∑ x, fixedBill W κ K X x ≤ (2 + 8*K*52) * baseBudget W κ X := by
  have ht : stopped W X ≤ baseBudget W κ X :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (count_single_nonneg hw hs X))
  unfold fixedBill bill
  rw [Finset.sum_add_distrib,← Finset.mul_sum,add_mul,mul_assoc (8*K)]
  have he : (∑ x, expense W X (fun R => ind (x ∈ doubles R.S))) = 2 * stopped W X :=
    removed_total hw hs ha
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num))
    (mul_le_mul_of_nonneg_left (rate_total hw hs ha κ) (by positivity))

end FromZero.Match
