-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MatchedLaw
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A} {X Y : Config A}
    {f : Config A → Config A} {R : Rule A}

/-- Identification of histories from X with a subset of the histories
from Y. An addition may leave some outcomes unmatched. -/
def Aligns (X Y : Config A) (f : Config A → Config A) :=
  f ∅ = ∅ ∧ (∀ T ∈ X.powerset, f T ∈ Y.powerset) ∧
  Set.InjOn f (↑X.powerset : Set (Config A))

def mapped (f : Config A → Config A) (R : Rule A) : Rule A :=
  ⟨f R.S, f R.prior,R.a,R.b⟩

omit [Fintype A] [DecidableEq A] in
lemma mapped_next (f : Config A → Config A) (R : Rule A) (T : Config A) (i : Bool) :
    mapped f (R.next T i) = (mapped f R).next (f T) i := by cases i <;> rfl

omit [Fintype A] [DecidableEq A] in
lemma mapped_first (hf : Aligns X Y f) (T : Config A) :
    mapped f (firstRule T) = firstRule (f T) := by simp [mapped,firstRule,hf.1]

def coin (F : Rule A → ℝ) (R : Rule A) (T : Config A) :=
  (F (R.next T true) + F (R.next T false))/2

lemma coin_nonneg {F : Rule A → ℝ}
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (ha : ∀ S, S.valid X → 0 ≤ F S) :
    ∀ T ∈ X.powerset, stepProb W X R T ≠ 0 → 0 ≤ coin F R T :=
  fun T _ ht => div_nonneg (add_nonneg (ha _ (stepProb_next_valid hw hs hr ht true))
    (ha _ (stepProb_next_valid hw hs hr ht false))) (by norm_num)

def stepCharge (W : Weights A) (X Y : Config A) (f : Config A → Config A) (R : Rule A) :=
  ind (doubles R.S ≠ doubles (f R.S)) +
    4 * loss X f (stepProb W X R) (stepProb W Y (mapped f R))

def covers (W : Weights A) (X Y : Config A) (f : Config A → Config A)
    (a b : Rule A → ℝ) :=
  ∀ R, R.valid X → (mapped f R).valid Y →
    remainderCost W X Y R (mapped f R) ≤ a R ∧
    remainderCost W X Y R (mapped f R) ≤ b (mapped f R)

theorem cover_step (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hf : Aligns X Y f) {a b : Rule A → ℝ}
    (ha : ∀ S, S.valid X → 0 ≤ a S) (hb : ∀ S, S.valid Y → 0 ≤ b S)
    (hc : covers W X Y f a b) (hr : R.valid X) (ht : (mapped f R).valid Y) :
    remainderCost W X Y R (mapped f R) ≤ stepCharge W X Y f R + (1/2:ℝ)*nextMean W X a R ∧
    remainderCost W X Y R (mapped f R) ≤ stepCharge W X Y f R + (1/2:ℝ)*nextMean W Y b (mapped f R) := by
  let R' := mapped f R
  have h := matched_law (r := afterCoin W X R) (s := afterCoin W Y R')
    (step_unit hw hs hr) (step_unit hw hs ht) hf.2.1 hf.2.2
    (fun _ _ h => coin_unit hw hs hr h) (fun _ _ h => coin_unit hw hs ht h)
    (coin a R) (coin b R') (coin_nonneg hw hs hr ha) (coin_nonneg hw hs ht hb)
    (by
      intro T _ hT hT'
      have hh (i : Bool) := hc _ (stepProb_next_valid hw hs hr hT i)
        (by rw [mapped_next]; exact stepProb_next_valid hw hs ht hT' i)
      simp only [mapped_next] at hh
      have he := coin_price hw hs hr ht hT hT'
      exact ⟨he.trans (div_le_div_of_nonneg_right
        (add_le_add (hh true).1 (hh false).1) (by norm_num)),he.trans
        (div_le_div_of_nonneg_right (add_le_add (hh true).2 (hh false).2) (by norm_num))⟩)
  have hn := next_price hw hs hr ht
  have h₁ : lossCost (affLoss Finset.univ (nextLaw W X R) (nextLaw W Y R')) ≤
      8*loss X f (stepProb W X R) (stepProb W Y R') + nextMean W X a R := by
    rw [nextMean,← step_prob_sum hw hs hr]
    exact h.1
  have h₂ : lossCost (affLoss Finset.univ (nextLaw W X R) (nextLaw W Y R')) ≤
      8*loss X f (stepProb W X R) (stepProb W Y R') + nextMean W Y b R' := by
    rw [nextMean,← step_prob_sum hw hs ht]
    exact h.2
  unfold R' at h₁ h₂
  unfold stepCharge
  change remainderCost W X Y R (mapped f R) ≤ ind (doubles R.S ≠ doubles (f R.S)) + _ at hn
  constructor
  · linarith only [h₁,hn]
  linarith only [h₂,hn]

end FromZero.Match
