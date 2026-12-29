-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProof
public import FromZero.InsertProof
public import FromZero.DiscountCover
public import FromZero.TailHoles
public import FromZero.ChargeTotals
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {X B : Config A} {R : Rule A}
    {dist : A → A → ℝ} {r : ℕ} {C : ℝ}

/-! ## Site hits in the growth process -/

/-- Expected number of defects at a site after two growth steps. -/
def hitSite (W : Weights A) (X : Config A) (x : A) (R : Rule A) :=
  twoStep W X R (fun _ _ _ _ T =>
    ind ((false,x) ∈ T) + ind ((true,x) ∈ T))

/-- Expected number of defects at a site after the first growth. -/
def firstHitSite (W : Weights A) (X : Config A) (x : A) :=
  started W X (fun _ _ T =>
    ind ((false,x) ∈ T) + ind ((true,x) ∈ T))

omit [DecidableEq A] in
/-- Summing both tags over the sites counts each defect exactly once. -/
lemma sum_site_indicators (T : Config A) :
    (∑ x : A, (ind ((false,x) ∈ T) + ind ((true,x) ∈ T))) =
      (T.card : ℝ) := by
  calc
    _ = ∑ u : Defect A, ind (u ∈ T) := by
      rw [Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
    _ = ∑ u ∈ T, ind (u ∈ T) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _)
        (fun _ _ hu => ite_eq_right hu)
    _ = ∑ _u ∈ T, (1 : ℝ) :=
      Finset.sum_congr rfl fun _ hu => ite_eq_left hu
    _ = _ := by simp

/-- The two-step site sum is the expected size at the second successor. -/
lemma sum_hitSite (W : Weights A) (X : Config A) (R : Rule A) :
    (∑ x, hitSite W X x R) =
      nextMean W X (nextMean W X (fun Q => (Q.S.card : ℝ))) R := by
  unfold hitSite
  rw [twoStep_sum]
  simp only [sum_site_indicators,twoStep,nextMean,Rule.next,ite_true,
    Bool.false_eq_true,ite_false,add_self_div_two]

/-- Conditioning on the seeds identifies the first site sum with
the expected size at the first successor of the initial rule. -/
lemma sum_firstHitSite (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) :
    (∑ x, firstHitSite W X x) =
      initialCost W X (nextMean W X (fun Q => (Q.S.card : ℝ))) := by
  unfold firstHitSite
  rw [started_sum]
  simpa only [sum_site_indicators,initialCost,future,nextMean] using
    started_config_eq_future_one hw hs ha (fun T => (T.card : ℝ))

/-! ## Discounted size at shifted horizons -/

lemma nextMean_card_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) :
    0 ≤ nextMean W X (fun Q => (Q.S.card : ℝ)) R := by
  apply nextMean_nonnegative hw hs hr
  exact fun _ _ => Nat.cast_nonneg _

/-- The current cost is the first term of its geometric discount.
All subsequent terms are nonnegative on valid rules. -/
lemma le_discount_of_nonnegative (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (hr : R.valid X) {f : Rule A → ℝ}
    (hf : ∀ Q, Q.valid X → 0 ≤ f Q) :
    f R ≤ discount W X f R := by
  rw [discount_equation hw hs hr f]
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num) ?_)
  apply nextMean_nonnegative hw hs hr
  exact fun _ hQ => discount_nonnegative hw hs hQ hf

/-- Averaging the one-step discount shift over the initial rule
preserves the factor of two. -/
lemma initialCost_discount_nextMean_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) (f : Rule A → ℝ)
    (hf : ∀ Q, Q.valid X → 0 ≤ f Q) :
    initialCost W X (discount W X (nextMean W X f)) ≤
      2 * initialCost W X (discount W X f) := by
  unfold initialCost
  rw [← start_linear W X (fun S => discount W X f (firstRule S)) 2]
  apply start_rule_mono hw hs ha
  intro S hS
  exact discount_nextMean_le hw hs hS (f := f) (hf _ hS)

/-- The discounted size starting at the first successor costs
at most twice the bound for all steps. -/
lemma initialCost_discount_next_card_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) :
    initialCost W X (discount W X
      (nextMean W X (fun Q => (Q.S.card : ℝ)))) ≤
      80 * (stopped W X + count W X W.seed.single) := by
  have h := initialCost_discount_nextMean_le hw hs ha
    (fun Q => (Q.S.card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  linarith only [h,all_step_size hw hs ha]

/-- Summing the discounted two-step site hits costs two shifts
of the geometric series in Proposition 4.1. -/
theorem hit_site_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) :
    (∑ x, initialCost W X (discount W X (hitSite W X x))) ≤
      160 * (stopped W X + count W X W.seed.single) := by
  rw [initialCost_discount_sum hw hs ha Finset.univ (hitSite W X)]
  simp_rw [sum_hitSite]
  have h := initialCost_discount_nextMean_le hw hs ha
    (nextMean W X (fun Q => (Q.S.card : ℝ)))
    (fun _ hQ => nextMean_card_nonneg hw hs hQ)
  linarith only [h,initialCost_discount_next_card_le hw hs ha]

/-- The first growth contributes the current term of the
once-shifted discounted size. -/
theorem first_hit_site_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) :
    (∑ x, firstHitSite W X x) ≤
      80 * (stopped W X + count W X W.seed.single) := by
  rw [sum_firstHitSite hw hs ha]
  refine le_trans ?_ (initialCost_discount_next_card_le hw hs ha)
  unfold initialCost
  apply start_rule_mono hw hs ha
  intro S hS
  apply le_discount_of_nonnegative hw hs hS
  exact fun _ hQ => nextMean_card_nonneg hw hs hQ

/-! ## Union bounds over sites -/

omit [Fintype A] [DecidableEq A] in
/-- A common defect supplies a witness at a site of Q.
Either tag contributes one to the site sum. -/
lemma site_hit_ind_le (T : Config A) (Q : Finset A)
    (hb : ∀ u ∈ B, u.2 ∈ Q) :
    ind (¬Disjoint T B) ≤
      ∑ x ∈ Q, (ind ((false,x) ∈ T) + ind ((true,x) ∈ T)) := by
  have hn (x : A) (_ : x ∈ Q) :
      0 ≤ ind ((false,x) ∈ T) + ind ((true,x) ∈ T) :=
    add_nonneg (ind_nonnegative _) (ind_nonnegative _)
  by_cases hd : Disjoint T B
  · simpa [ind,hd] using Finset.sum_nonneg hn
  obtain ⟨⟨b,x⟩,ht,hu⟩ := Finset.not_disjoint_iff.mp hd
  have hx : x ∈ Q := hb (b,x) hu
  refine le_trans ?_ (Finset.single_le_sum hn hx)
  cases b
  · exact le_add_of_le_of_nonneg (ind_mono (fun _ => ht)) (ind_nonnegative _)
  · exact le_add_of_nonneg_of_le (ind_nonnegative _) (ind_mono (fun _ => ht))

/-- The probability of meeting B after two steps is bounded by
the sum of the two-step site costs over any cover of its sites. -/
theorem two_hit_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (_ha : allowed X) (hr : R.valid X) (Q : Finset A)
    (hb : ∀ u ∈ B, u.2 ∈ Q) :
    twoStep W X R (fun _ _ _ _ T => ind (¬Disjoint T B)) ≤
      ∑ x ∈ Q, hitSite W X x R := by
  unfold hitSite
  rw [twoStep_sum]
  apply twoStep_mono hw hs hr
  intro π hπ τ hτ i
  exact fun _ _ _ _ => site_hit_ind_le _ Q hb

/-- The corresponding union bound for the first growth. -/
theorem first_hit_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (Q : Finset A) (hb : ∀ u ∈ B, u.2 ∈ Q) :
    meetAfter W X B ≤ ∑ x ∈ Q, firstHitSite W X x := by
  unfold meetAfter firstHitSite
  rw [started_sum]
  apply started_mono hw hs ha
  intro π _ S _ τ _
  exact site_hit_ind_le (firstSet π τ S) Q hb

end Match

end FromZero
