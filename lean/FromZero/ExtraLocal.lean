-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SiteRates
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

/-! ## Local extra rates in Proposition 4.1 -/

/-- The direct site cost is nonnegative at the initial phase and
at every subsequent rule, including rules outside the support. -/
lemma directHit_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (I : Option (Rule A)) (x : A) :
    0 ≤ directHit W X I x := by
  let g (T : Config A) := ind ((false,x) ∈ T) + ind ((true,x) ∈ T)
  have hg (T : Config A) : 0 ≤ g T :=
    add_nonneg (ind_nonnegative _) (ind_nonnegative _)
  cases I with
  | none =>
    change 0 ≤ started W X (fun _ _ T => g T)
    rw [started_config_eq_future_one hw hs ha g,
      ← startMean_const W (partition_pos W hw hs ha false) 0]
    apply start_rule_mono hw hs ha
    intro S hS
    change 0 ≤ nextMean W X (fun R => g R.S) (firstRule S)
    exact nextMean_nonnegative hw hs hS fun R _ => hg R.S
  | some R =>
    exact twoStep_nonnegative hw hs X R (fun _ _ _ _ T => g T)
      (fun _ _ _ _ T => hg T)

/-- Each addition preserves allowedness, so its hit cost on the
enlarged configuration is nonnegative. -/
lemma phaseHit_nonneg_on_additions (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X)
    (dist : A → A → ℝ) (r : ℕ) (I : Option (Rule A)) :
    ∀ B ∈ additions dist r X, 0 ≤ phaseHit W (X ∪ B) B I := by
  intro B hB
  have hb : addition dist r X B := (Finset.mem_filter.mp hB).2
  exact phaseHit_nonneg hw hs (allowed_union ha hb.1 hb.2.2.1) B I

/-- Both the direct site cost and the costs assigned to its anchor
are nonnegative. -/
lemma extraRate_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (dist : A → A → ℝ) (r : ℕ)
    (I : Option (Rule A)) (x : A) :
    0 ≤ extraRate W dist r X I x := by
  unfold extraRate
  exact add_nonneg (directHit_nonneg hw hs ha I x)
    (atAnchor_nonneg (phaseHit_nonneg_on_additions hw hs ha dist r I) x)

/-- On the smaller configuration, the anchor of the addition
belongs to every cover of its sites and carries its entire hit cost. -/
lemma extra_smaller (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hb : addition dist r X B)
    (hq : ∀ u ∈ B, u.2 ∈ Q) (I : Option (Rule A)) :
    phaseHit W (X ∪ B) B I ≤ ∑ x ∈ Q, extraRate W dist r X I x := by
  have hB : B ∈ additions dist r X :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ B,hb⟩
  unfold extraRate
  rw [Finset.sum_add_distrib]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun x _ => directHit_nonneg hw hs ha I x) ?_
  exact atAnchor_covers
    (phaseHit_nonneg_on_additions hw hs ha dist r I) hB hb.2.1 hq

/-- On the larger configuration, the direct site costs cover the
hit event by the first-growth or two-step union bound. -/
lemma extra_larger (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (dist : A → A → ℝ) (r : ℕ)
    (hq : ∀ u ∈ B, u.2 ∈ Q) (hi : admissible X I) :
    phaseHit W X B I ≤ ∑ x ∈ Q, extraRate W dist r X I x := by
  unfold extraRate
  rw [Finset.sum_add_distrib]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun x _ =>
    atAnchor_nonneg (phaseHit_nonneg_on_additions hw hs ha dist r I) x)
  cases I with
  | none => exact first_hit_le hw hs ha Q hq
  | some R => exact two_hit_le (R := R) hw hs ha hi Q hq

end Match

end FromZero
