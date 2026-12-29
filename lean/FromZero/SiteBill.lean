-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CompareExit
public import FromZero.ExtraLocal
public import FromZero.FullRate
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

def mixedRate (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (κ : ℝ) (X : Config A)
    (q : Bool) (I : Option (Rule A)) (x : A) :=
  rate W κ X I x + if q then 0 else extraRate W dist r X I x

def fixedBill (W : Weights A) (κ K : ℝ) (X : Config A) :=
  bill W X K (rate W κ X)

def extraBill (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (K : ℝ) (X : Config A) (x : A) :=
  8*K * rateCost W X (extraRate W dist r X) x

def supportBill (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (κ K : ℝ)
    (X : Config A) (Q : Finset A) (q : Bool) :=
  ∑ x ∈ Q, (fixedBill W κ K X x + if q then 0 else extraBill W dist r K X x)

lemma rate_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (κ : ℝ) (I : Option (Rule A)) (x : A) :
    0 ≤ rate W κ X I x :=
  add_nonneg (phase_nonneg hw hs ha _ _ _) (phase_nonneg hw hs ha _ _ _)

lemma mixed_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (dist : A → A → ℝ) (r : ℕ) (κ : ℝ) (q : Bool)
    (I : Option (Rule A)) (x : A) : 0 ≤ mixedRate W dist r κ X q I x := by
  refine add_nonneg (rate_nonneg hw hs ha _ _ _) ?_
  split
  · exact le_rfl
  exact extraRate_nonneg hw hs ha dist r I x

lemma price_le_mixed (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (dist : A → A → ℝ) (r : ℕ) (κ : ℝ) (q : Bool)
    (I : Option (Rule A)) (Q : Finset A) :
    priceAt W κ X Q I ≤ ∑ x ∈ Q, mixedRate W dist r κ X q I x := by
  rw [← rate_sums]
  refine Finset.sum_le_sum fun x _ => le_add_of_nonneg_right ?_
  split
  · exact le_rfl
  exact extraRate_nonneg hw hs ha dist r I x

lemma fee_le_bill (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hk : 0 ≤ K) (dist : A → A → ℝ) (r : ℕ) (κ : ℝ) (q : Bool)
    (Q : Finset A) :
    totalFee W X K Q (mixedRate W dist r κ X q) ≤ supportBill W dist r κ K X Q q := by
  refine (bill_le hw hs ha hk Q _ (mixed_nonneg hw hs ha dist r κ q)).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  cases q
  · simp only [mixedRate,rateCost,bill,fixedBill,extraBill,Bool.false_eq_true,ite_false,
      expense_add hw hs ha]
    ring
  simp [mixedRate,rateCost,bill,fixedBill]

lemma routeFactor_pos (hk : 1 ≤ K) (hc : 0 < C) (r : ℕ) :
    0 < 2 * routeFactor K C r := by unfold routeFactor; positivity

theorem Tracks.price_uniform (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hd : ∀ a b, dist a b = dist b a)
    (hc : 0 < C) (hl : ∀ X, allowed X → StepBound W dist r κ C X)
    (hk : 1 ≤ K) (h : Transfers W dist r κ K)
    (hf : Tracks Q B dist r X Y j f) (hj : j ≤ 2*r)
    (ha : allowed X) (hi : admissible X I)
    (hb : B = ∅ ∨ addition dist r X B) (hy : Disjoint Y B)
    (hq : ∀ u ∈ B, u.2 ∈ Q) {q : Bool} (he : q = true → B = ∅) :
    let l := loss X f (phaseProb W X I) (phaseProb W (Y ∪ B) (pushRule f I))
    let D := 2 * routeFactor K C r
    l ≤ D * (∑ x ∈ Q, mixedRate W dist r κ X q I x) ∧
    l ≤ D * (∑ x ∈ Q, mixedRate W dist r κ (Y ∪ B) q (pushRule f I) x) := by
  have hD := (routeFactor_pos hk hc r).le
  obtain ⟨hY,hJ⟩ := hf.admissible_end ha hi
  dsimp only
  rcases hb with rfl|hb
  · rw [Finset.union_empty]
    have h' := hf.loss_both hw hs hd hc hl hk h hj ha hi
    have hp : routeFactor K C r ≤ 2 * routeFactor K C r := by linarith only [hD]
    exact ⟨h'.1.trans (mul_le_mul hp (price_le_mixed hw hs ha dist r κ q I Q)
      (price_nonneg hw hs ha _ _ _) hD),
      h'.2.trans (mul_le_mul hp (price_le_mixed hw hs hY dist r κ q _ Q)
        (price_nonneg hw hs hY _ _ _) hD)⟩
  have hn : q ≠ true := by
    intro ht
    have hh := hb.2.1
    rw [he ht] at hh
    simp [holes] at hh
  obtain ⟨h₁,h₂⟩ := hf.with_addition hw hs hd hc hl hk h hj ha hi hb hy
  have hZ := allowed_union hY hy hb.2.2.1
  have hT := admissible_add hJ (Tracks.addition_end hb hy)
  simp only [mixedRate,ite_eq_right hn,Finset.sum_add_distrib,rate_sums]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (extra_smaller hw hs ha hb hq I)) hD),
    h₂.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (extra_larger hw hs hZ dist r hq hT)) hD)⟩

end FromZero.Match
