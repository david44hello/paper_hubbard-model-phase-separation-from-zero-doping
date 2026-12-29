-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DiscountCover
public import FromZero.InsertProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

section

variable {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {X : Config A} {R : Rule A}

/-! ## Discounted growth of the hole count -/

lemma discount_add (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (f g : Rule A → ℝ) :
    discount W X (fun Q => f Q + g Q) R =
      discount W X f R + discount W X g R := by
  let I : Finset Bool := {true,false}
  let F : Bool → Rule A → ℝ := fun i => bif i then f else g
  have hne : true ≠ false := by simp
  simpa only [I,Finset.sum_pair hne,F,Bool.cond_true,Bool.cond_false] using
    (discount_sum hw hs hr I F).symm

/-- Every new hole is charged to a doublon in the grown set.
Both successor rules have this same current set. -/
lemma nextMean_holes_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) :
    nextMean W X (fun Q => ((holes Q.S).card : ℝ)) R ≤
      ((holes R.S).card : ℝ) +
        2 * nextMean W X (fun Q => ((doubles Q.S).card : ℝ)) R := by
  simp only [nextMean,Rule.next,ite_true,Bool.false_eq_true,
    ite_false,add_self_div_two]
  rw [← step_factor,← step_const hw hs hr ((holes R.S).card : ℝ),← step_add]
  apply step_mono hw hs hr
  intro π hπ τ hτ
  have h : Step X R.S (grow R.S R.prior π τ) :=
    ⟨R,hr,rfl,π,τ,hπ,hτ,rfl⟩
  exact_mod_cast step_count h

/-- Discount the one-step hole inequality and absorb half the
discounted hole count using the geometric recursion. -/
theorem discount_holes_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) :
    discount W X (fun Q => ((holes Q.S).card : ℝ)) R ≤
      2 * ((holes R.S).card : ℝ) +
        4 * discount W X (fun Q => ((doubles Q.S).card : ℝ)) R := by
  let H : Rule A → ℝ := fun Q => (holes Q.S).card
  let D : Rule A → ℝ := fun Q => (doubles Q.S).card
  have hm : discount W X (nextMean W X H) R ≤
      discount W X H R + 2 * discount W X (nextMean W X D) R := by
    rw [← discount_factor,← discount_add hw hs hr]
    apply discount_mono hw hs hr
    intro Q hQ
    exact nextMean_holes_le hw hs hQ
  have he := discount_equation hw hs hr H
  rw [← discount_nextMean hw hs hr H] at he
  have hd := discount_nextMean_le hw hs hr (f := D) (Nat.cast_nonneg _)
  change discount W X H R ≤ 2 * H R + 4 * discount W X D R
  linarith only [hm,he,hd]

/-- The total discounted size includes one further copy of the
discounted doublon count. -/
theorem discount_card_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) :
    discount W X (fun Q => (Q.S.card : ℝ)) R ≤
      2 * ((holes R.S).card : ℝ) +
        5 * discount W X (fun Q => ((doubles Q.S).card : ℝ)) R := by
  calc
    _ ≤ discount W X (fun Q =>
        ((holes Q.S).card : ℝ) + ((doubles Q.S).card : ℝ)) R := by
      apply discount_mono hw hs hr
      intro Q _
      exact_mod_cast (card_split Q.S).1
    _ ≤ _ := by
      rw [discount_add hw hs hr]
      linarith only [discount_holes_le hw hs hr]

/-! ## Initial holes and single marks -/

/-- The holes of selected pairs are distinct and disjoint from the
selected single marks. -/
lemma holes_seedSet_card {π P : Pairs A} {H : Finset A}
    (hπ : Valid X π) (hP : P ⊆ π) (hH : H ⊆ marks X π) :
    (holes (seedSet P H)).card = P.card + H.card := by
  have hi : Set.InjOn Prod.fst {p : A × A | p ∈ P} :=
    hπ.2.2.2.mono fun _ hp => hP hp
  have hd : Disjoint H (P.image Prod.fst) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx'
    exact (Finset.mem_sdiff.mp (hH hx)).2
      (Finset.mem_image_of_mem Prod.fst (hP hp))
  rw [holes_seedSet,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injOn hi,add_comm]

lemma start_add (W : Weights A) (X : Config A) (f g : Config A → ℝ) :
    startMean W X (fun _ S => f S + g S) =
      startMean W X (fun _ S => f S) + startMean W X (fun _ S => g S) := by
  rw [← sub_eq_iff_eq_add,← start_sub]
  simp only [add_sub_cancel_right]

/-- Subtracting the initial doublons leaves exactly the selected
single marks. Their conditional expectation is the sum of the
single seed rates over the marks of the matching. -/
theorem startMean_holes (W : Weights A) (X : Config A) :
    startMean W X (fun _ S => ((holes S).card : ℝ)) =
      startMean W X (fun _ S => ((doubles S).card : ℝ)) +
        count W X W.seed.single := by
  rw [add_comm,← sub_eq_iff_eq_add,← start_sub,count_eq_mean]
  unfold startMean
  refine mean_congr_valid W X false fun π hπ => ?_
  calc
    _ = ∑ P ∈ π.powerset,
        bernoulli (fun p => W.seed.pair p.1 p.2) π P *
          (∑ x ∈ marks X π, W.seed.single x) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have hp := Finset.mem_powerset.mp hP
      rw [← bernoulli_card W.seed.single (marks X π),Finset.mul_sum]
      refine Finset.sum_congr rfl fun H hH => ?_
      dsimp only
      rw [holes_seedSet_card hπ hp (Finset.mem_powerset.mp hH),
        doubles_seedSet_card hπ hp,Nat.cast_add,add_sub_cancel_left,mul_assoc]
    _ = _ := by rw [← Finset.sum_mul,bernoulli_sum,one_mul]

lemma stopped_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) : 0 ≤ stopped W X :=
  (startMean_doubles_nonneg W hw hs ha).trans
    (startMean_doubles_le_stopped W hw hs ha)

lemma count_single_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (X : Config A) : 0 ≤ count W X W.seed.single :=
  count_nonnegative W X (fun π => (weight_pos W hw hs X false π).le)
    W.seed.single (fun x => (hs.1 x).1)

/-- Each selected pair contributes at most two defects and each
selected single mark contributes one. -/
theorem startMean_card_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) :
    startMean W X (fun _ S => (S.card : ℝ)) ≤
      2 * stopped W X + count W X W.seed.single := by
  calc
    _ ≤ startMean W X (fun _ S =>
        ((holes S).card : ℝ) + ((doubles S).card : ℝ)) := by
      apply start_rule_mono hw hs ha
      intro S _
      exact_mod_cast (card_split S).1
    _ ≤ _ := by
      rw [start_add,startMean_holes]
      linarith only [startMean_doubles_le_stopped W hw hs ha]

/-- Uniform initial size estimate for Proposition 4.1. -/
theorem initial_step_size (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) :
    startMean W X (fun _ S => (S.card : ℝ)) ≤
      4 * (stopped W X + count W X W.seed.single) := by
  linarith only [startMean_card_le hw hs ha,stopped_nonneg hw hs ha,
    count_single_nonneg hw hs X]

/-- Average the discounted size estimate at the first rule.
The normalized stopping law accounts for the factor of two
in the discounted doublon expectation. -/
theorem initialCost_discount_card_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) :
    initialCost W X (discount W X (fun R => (R.S.card : ℝ))) ≤
      12 * stopped W X + 2 * count W X W.seed.single := by
  unfold initialCost
  calc
    _ ≤ startMean W X (fun _ S =>
        2 * ((holes S).card : ℝ) +
          5 * discount W X (fun Q => ((doubles Q.S).card : ℝ))
            (firstRule S)) := by
      apply start_rule_mono hw hs ha
      intro S hS
      exact discount_card_le hw hs hS
    _ ≤ _ := by
      rw [start_add,start_linear,start_linear,startMean_holes,
        startMean_discount_doubles hw hs ha]
      linarith only [startMean_doubles_le_stopped W hw hs ha]

end

/-- Uniform bound on the expected discounted size of all steps
in Proposition 4.1. -/
theorem all_step_size {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) {X : Config A} (ha : allowed X) :
    initialCost W X (discount W X (fun R => (R.S.card:ℝ))) ≤
      40 * (stopped W X + count W X W.seed.single) := by
  linarith only [initialCost_discount_card_le hw hs ha,stopped_nonneg hw hs ha,
    count_single_nonneg hw hs X]

end Match

end FromZero
