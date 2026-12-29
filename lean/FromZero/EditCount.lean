-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CountEndpoints
public import FromZero.HitBudget
public import FromZero.ExactStarted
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
    {u : Defect A} {z : A} {κ C K : ℝ} {g : A → ℝ} {δ H : ℝ} {q : Bool} {M : ℝ}

def activityAt (W : Weights A) (X : Config A) (x : A) :=
  startActive W X (false,x) + startActive W X (true,x)

def addedAt (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (X : Config A) :=
  atAnchor (additions dist r X) (fun B => meetAfter W (X ∪ B) B)

def extraOn (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (X : Config A) (Q : Finset A) (q : Bool) :=
  if q then 0 else ∑ x ∈ Q, addedAt W dist r X x

lemma activity_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (x : A) : 0 ≤ activityAt W X x :=
  add_nonneg (charge_positive hw hs ha _).1 (charge_positive hw hs ha _).1

lemma activity_eq (W : Weights A) (X : Config A) (Q : Finset A) :
    ∑ x ∈ Q, activityAt W X x = activeSum W X (onSites Q) := by
  unfold activityAt activeSum onSites
  rw [Finset.sum_add_distrib,Finset.sum_product,Fintype.sum_bool,add_comm]

lemma addedAt_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (dist : A → A → ℝ) (r : ℕ) (x : A) :
    0 ≤ addedAt W dist r X x :=
  atAnchor_nonneg (phaseHit_nonneg_on_additions hw hs ha dist r none) x

lemma extraOn_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (dist : A → A → ℝ) (r : ℕ) (Q : Finset A) (q : Bool) :
    0 ≤ extraOn W dist r X Q q := by
  unfold extraOn
  split
  · exact le_rfl
  exact Finset.sum_nonneg fun x _ => addedAt_nonneg hw hs ha dist r x

lemma activity_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hp : ∀ x y, W.seed.pair x y = 0) :
    ∑ x, activityAt W X x ≤ 3 * pathCost W X W.seed.single := by
  unfold activityAt
  rw [sum_site_tags (startActive W X),← started_doubles_exact hw hs ha hp]
  exact startActive_total hw hs ha

lemma addedAt_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hp : ∀ x y, W.seed.pair x y = 0)
    (hc : 0 < C) (hk : 0 < K) (hl : ∀ Y, allowed Y → LocalBound W dist r K Y)
    (hi : InsertBound W dist r C X) :
    (∑ x, addedAt W dist r X x) ≤ (C + 3*K^2*C) *
      (pathCost W X W.seed.single + count W X W.seed.single) :=
  (atAnchor_total (phaseHit_nonneg_on_additions hw hs ha dist r none)).trans
    (seed_sum_path hw hs ha hp hc hk hl hi (started_doubles_exact hw hs ha hp))

def withinCost (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (Q : Finset A) (q : Bool)
    (X : Config A) (M δ l : ℝ) :=
  l ≤ M * (3*(r:ℝ)+1) ∧ l ≤ M * (motionCost W X Q δ + extraOn W dist r X Q q)

lemma cost_of_charge (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hQ : Q.card ≤ r) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 ≤ M) {a l : ℝ} (h₁ : a ≤ 1) (h₂ : a ≤ extraOn W dist r X Q q)
    (hl : l ≤ M * (motionCost W X Q δ + a)) : withinCost W dist r Q q X M δ l :=
  ⟨hl.trans (mul_le_mul_of_nonneg_left (add_le_add
    ((motionCost_le hw hs ha Q hδ).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hQ)
      (by norm_num))) h₁) hm),
   hl.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) hm)⟩

lemma cost_no_add (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hQ : Q.card ≤ r) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 ≤ M) {l : ℝ} (hl : l ≤ M * motionCost W X Q δ) :
    withinCost W dist r Q q X M δ l :=
  cost_of_charge hw hs ha hQ hδ hm zero_le_one (extraOn_nonneg hw hs ha dist r Q q)
    (by rwa [add_zero])

theorem Tracks.edit_count (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hd : ∀ a b, dist a b = dist b a)
    (hc : 0 < C) (hl : ∀ T, allowed T → CountBound W dist r C T)
    (hk : 1 ≤ K) (ht : MotionComparison W dist r K)
    (hh : 1 ≤ H) (hm : Transfers W dist r κ H)
    (hf : Tracks Q B dist r X Y j f) (hj : j ≤ 2*r)
    (ha : allowed X) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, g x ≤ 4 * W.seed.single x) (hδ : onSupport Q g δ)
    (hQ : Q.card ≤ r) (h₀ : δ ∈ Set.Icc (0:ℝ) 1)
    (hb : B = ∅ ∨ addition dist r X B) (hy : Disjoint Y B) (hq : ∀ u ∈ B, u.2 ∈ Q)
    (he : q = true → B = ∅) :
    let l := (count W (Y ∪ B) g - count W X g)^2
    let D := countFactor K C H r
    withinCost W dist r Q q X D δ l ∧ withinCost W dist r Q q (Y ∪ B) D δ l := by
  have hY := hf.allowed_iff.mpr ha
  have hm' := (countFactor_pos hk hc hh r).le
  dsimp only
  rcases hb with rfl|hb
  · rw [Finset.union_empty]
    have hu : routeFactor K (8*C) r ≤ countFactor K C H r := by
      unfold countFactor
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_left
        (by unfold routeFactor; positivity) (by norm_num)) (by positivity)
    obtain ⟨h₁,h₂⟩ := hf.count_both hw hs hc hl hk ht hj ha hg hp hδ
    exact ⟨cost_no_add hw hs ha hQ h₀ hm' (h₁.trans (mul_le_mul_of_nonneg_right hu
      (motionCost_nonneg hw hs ha _ _))),cost_no_add hw hs hY hQ h₀ hm'
      (h₂.trans (mul_le_mul_of_nonneg_right hu (motionCost_nonneg hw hs hY _ _)))⟩
  obtain ⟨h₁,h₂⟩ := hf.count_added hw hs hd hc hl hk ht hh hm hj ha hg hp hδ hb hy hq
  have hn : q ≠ true := by
    intro h
    have hp := hb.2.1
    rw [he h] at hp
    simp [holes] at hp
  have ha' := allowed_union ha hb.1 hb.2.2.1
  refine ⟨cost_of_charge hw hs ha hQ h₀ hm' (meet_le_one hw hs ha' B) ?_ h₁,
    cost_no_add hw hs (allowed_union hY hy hb.2.2.1) hQ h₀ hm' h₂⟩
  rw [extraOn,ite_eq_right hn]
  exact atAnchor_covers (phaseHit_nonneg_on_additions hw hs ha dist r none)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩) hb.2.1 hq

end FromZero.Match
