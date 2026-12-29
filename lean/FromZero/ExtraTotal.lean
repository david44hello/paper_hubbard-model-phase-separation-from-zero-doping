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

/-! ## Total extra cost in Proposition 4.1 -/

/-- The two additional base contributions are nonnegative, so the
extra budget covers the budget used in the site hit estimates. -/
private lemma extra_size_budget_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (X : Config A) :
    stopped W X + count W X W.seed.single ≤ extraBudget W X := by
  have hb (x : A) : 0 ≤ W.seed.base x := (hs.2 x x).1
  have hsum : 0 ≤ ∑ x, W.seed.base x :=
    Finset.sum_nonneg fun x _ => hb x
  have hcount : 0 ≤ count W X W.seed.base :=
    count_nonnegative W X (fun π => (weight_pos W hw hs X false π).le)
      W.seed.base hb
  rw [extraBudget,count_add W X W.seed.single W.seed.base]
  exact add_le_add (le_add_of_nonneg_right hsum) (le_add_of_nonneg_right hcount)

/-- Separate the direct hits from the anchored additions at a site.
The anchor is fixed throughout the discounted expectation. -/
private lemma extra_site_split_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X)
    (dist : A → A → ℝ) (r : ℕ) (x : A) :
    rateCost W X (extraRate W dist r X) x ≤
      (firstHitSite W X x +
        atAnchor (additions dist r X) (fun B => meetAfter W (X ∪ B) B) x) +
      (expense W X (hitSite W X x) +
        atAnchor (additions dist r X) (fun B => expense W X (twiceHit W X B)) x) := by
  let D := additions dist r X
  let g (R : Rule A) := atAnchor D (fun B => twiceHit W X B R) x
  unfold rateCost
  refine add_le_add le_rfl ?_
  change expense W X (fun R => hitSite W X x R + g R) ≤ _
  calc
    _ ≤ expense W X (hitSite W X x) + expense W X g := by
      unfold expense initialCost
      rw [← start_add W X
        (fun S => discount W X (hitSite W X x) (firstRule S))
        (fun S => discount W X g (firstRule S))]
      apply start_rule_mono hw hs ha
      intro S hS
      exact (discount_add hw hs hS (hitSite W X x) g).le
    _ = _ := by
      refine congrArg (expense W X (hitSite W X x) + ·) ?_
      exact atAnchor_discount (D := D) hw hs ha (twiceHit W X) x

/-- The initial seed charge fits in one copy of the extra budget.
When the seeds miss the addition, the comparison of seed laws costs
two factors of the local comparison constant. -/
private lemma extra_seed_anchors_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) (hc : 0 < C) (hk : 0 < K)
    (hl : ∀ Y, allowed Y → LocalBound W dist r K Y)
    (hi : InsertBound W dist r C X) :
    (∑ x, atAnchor (additions dist r X)
      (fun B => meetAfter W (X ∪ B) B) x) ≤
      C * extraBudget W X +
        K^2*C * expense W X (nextMean W X (fun S => (S.S.card : ℝ))) := by
  have hn (B : Config A) (hB : B ∈ additions dist r X) :
      0 ≤ meetAfter W (X ∪ B) B := by
    have hb : addition dist r X B := (Finset.mem_filter.mp hB).2
    exact meetAfter_nonnegative hw hs (allowed_union ha hb.1 hb.2.2.1) B
  refine (atAnchor_total hn).trans ?_
  refine (seedHit_sum hw hs ha hi (sq_nonneg K)
    (fun _ hb => seed_unhit hw hs hk hl hb ha)).trans ?_
  apply add_le_add
  · rw [← mul_add,← mul_add,extraBudget,add_comm (stopped W X)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl
        (startMean_doubles_le_stopped W hw hs ha)) le_rfl) hc.le
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg K) hc.le)
    unfold expense initialCost
    apply start_rule_mono hw hs ha
    intro S hS
    apply le_discount_of_nonnegative hw hs hS
    exact fun _ hQ => nextMean_card_nonneg hw hs hQ

/-- Sum the discounted hits of additions over their anchors.
The insertion estimate applies at the first successor and, after
the unhit comparison, at the second successor. -/
private lemma extra_step_anchors_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) (hk : 0 < K)
    (hl : ∀ Y, allowed Y → LocalBound W dist r K Y)
    (hi : InsertBound W dist r C X) :
    (∑ x, atAnchor (additions dist r X)
      (fun B => expense W X (twiceHit W X B)) x) ≤
      C * expense W X (nextMean W X (fun S => (S.S.card : ℝ))) +
        K^2*C * expense W X
          (nextMean W X (nextMean W X (fun S => (S.S.card : ℝ)))) := by
  have hn (B : Config A) (hB : B ∈ additions dist r X) :
      0 ≤ expense W X (twiceHit W X B) := by
    have hb : addition dist r X B := (Finset.mem_filter.mp hB).2
    unfold expense initialCost
    rw [← startMean_const W (partition_pos W hw hs ha false) 0]
    apply start_rule_mono hw hs ha
    intro S hS
    apply discount_nonnegative hw hs hS
    intro R _
    exact phaseHit_nonneg hw hs (allowed_union ha hb.1 hb.2.2.1) B (some R)
  refine (atAnchor_total hn).trans ?_
  unfold expense
  rw [initialCost_discount_sum hw hs ha (additions dist r X) (twiceHit W X)]
  unfold initialCost
  rw [← start_linear,← start_linear,← start_add]
  apply start_rule_mono hw hs ha
  intro S hS
  rw [← discount_factor,← discount_factor,← discount_add hw hs hS]
  apply discount_mono hw hs hS
  intro R hr
  exact twiceHit_sum hw hs ha hi (sq_nonneg K)
    (fun _ hb => step_unhit hw hs hk hl hb hr) hr

/-- Proposition 4.1. The direct hits cost 240 copies of the budget.
The anchored additions contribute the initial seed charge, the
once-shifted insertion charge and both unhit comparison charges. -/
theorem extra_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hc : 0 < C) (hk : 0 < K)
    (hl : ∀ Y, allowed Y → LocalBound W dist r K Y)
    (hi : InsertBound W dist r C X) :
    (∑ x, rateCost W X (extraRate W dist r X) x) ≤
      (240 + 81*C + 240*K^2*C) * extraBudget W X := by
  let m := nextMean W X (fun S => (S.S.card : ℝ))
  have hb := extra_size_budget_le hw hs X
  have h80 := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 80)
  have h160 := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 160)
  have hkc : 0 ≤ K^2*C := mul_nonneg (sq_nonneg K) hc.le
  have h₁ : expense W X m ≤ 80 * extraBudget W X :=
    (initialCost_discount_next_card_le hw hs ha).trans h80
  have h₂ : expense W X (nextMean W X m) ≤ 160 * extraBudget W X := by
    calc
      _ ≤ 2 * expense W X m :=
        initialCost_discount_nextMean_le hw hs ha m
          (fun _ hQ => nextMean_card_nonneg hw hs hQ)
      _ ≤ 2 * (80 * extraBudget W X) :=
        mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = _ := by ring
  have hseed := (extra_seed_anchors_le hw hs ha hc hk hl hi).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hkc))
  have hstep := (extra_step_anchors_le hw hs ha hk hl hi).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hc.le)
      (mul_le_mul_of_nonneg_left h₂ hkc))
  have hsites := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => extra_site_split_le hw hs ha dist r x)
  simp only [Finset.sum_add_distrib] at hsites
  refine hsites.trans ?_
  refine (add_le_add
    (add_le_add ((first_hit_site_total hw hs ha).trans h80) hseed)
    (add_le_add ((hit_site_total hw hs ha).trans h160) hstep)).trans_eq ?_
  ring

end Match

end FromZero
