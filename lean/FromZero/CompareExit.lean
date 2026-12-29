-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BalancedLoss
public import FromZero.DoubleChange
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

def continuationFee (K : ℝ) (Q : Finset A)
    (a : Option (Rule A) → A → ℝ) (R : Rule A) :=
  (∑ x ∈ Q, ind (x ∈ doubles R.S)) + 4 * (K * ∑ x ∈ Q, a (some R) x)

def totalFee (W : Weights A) (X : Config A) (K : ℝ) (Q : Finset A)
    (a : Option (Rule A) → A → ℝ) :=
  8 * (K * ∑ x ∈ Q, a none x) + expense W X (continuationFee K Q a)

lemma continuationFee_nonneg (hk : 0 ≤ K) {a : Option (Rule A) → A → ℝ}
    (hn : ∀ I x, 0 ≤ a I x) (Q : Finset A) (R : Rule A) :
    0 ≤ continuationFee K Q a R :=
  add_nonneg (Finset.sum_nonneg fun _ _ => ind_nonnegative _)
    (mul_nonneg (by norm_num) (mul_nonneg hk (Finset.sum_nonneg fun _ _ => hn _ _)))

lemma Tracks.allowed_iff (hf : Tracks Q B dist r X Y j f) : allowed Y ↔ allowed X := by
  induction hf with
  | refl => rfl
  | step u z _ _ _ _ _ _ ih => exact ih.trans (allowed_image_move u z)

theorem Tracks.exit_cost (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hk : 0 ≤ K) (hf : Tracks Q B dist r X Y j f)
    (ha : allowed X) (he : allowed (Y ∪ B))
    {a b : Option (Rule A) → A → ℝ} (h₁ : ∀ I x, 0 ≤ a I x) (h₂ : ∀ I x, 0 ≤ b I x)
    (hc : ∀ I, admissible X I →
      let l := loss X f (phaseProb W X I) (phaseProb W (Y ∪ B) (pushRule f I))
      l ≤ K * (∑ x ∈ Q, a I x) ∧ l ≤ K * (∑ x ∈ Q, b (pushRule f I) x)) :
    let c := affLoss Finset.univ (removeProb W X) (removeProb W (Y ∪ B))
    c ≤ totalFee W X K Q a ∧ c ≤ totalFee W (Y ∪ B) K Q b := by
  intro c
  have hA := hf.aligns.bigger B
  have hC := cover_discount hw hs hA (fun S _ => continuationFee_nonneg hk h₁ Q S)
    (fun S _ => continuationFee_nonneg hk h₂ Q S) (by
      intro R hr _
      obtain ⟨hp,hq⟩ := hc (some R) hr
      obtain ⟨hv,ht⟩ := hf.double_change R.S
      exact ⟨add_le_add hv (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4)),
        add_le_add ht (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))⟩)
  obtain ⟨hp,hq⟩ := cover_initial hw hs ha he hA
    (fun _ hr => discount_nonnegative hw hs hr (fun S _ => continuationFee_nonneg hk h₁ Q S))
    (fun _ hr => discount_nonnegative hw hs hr (fun S _ => continuationFee_nonneg hk h₂ Q S)) hC
  obtain ⟨hv,ht⟩ := hc none trivial
  exact ⟨hp.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 8)) le_rfl),
    hq.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)) le_rfl)⟩

end FromZero.Match
