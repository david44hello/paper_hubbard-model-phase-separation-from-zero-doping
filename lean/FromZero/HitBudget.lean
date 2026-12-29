-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstComponent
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

/-! ## Size of the first growth -/

/-- Each doublon in the successor accounts for itself and at most
two new holes. The old holes contribute their current count. -/
lemma nextMean_card_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) :
    nextMean W X (fun Q => (Q.S.card : ℝ)) R ≤
      ((holes R.S).card : ℝ) +
        3 * nextMean W X (fun Q => ((doubles Q.S).card : ℝ)) R := by
  calc
    _ ≤ nextMean W X (fun Q => ((holes Q.S).card : ℝ)) R +
        nextMean W X (fun Q => ((doubles Q.S).card : ℝ)) R := by
      simp only [nextMean,Rule.next,ite_true,Bool.false_eq_true,
        ite_false,add_self_div_two]
      rw [← step_add]
      apply step_mono hw hs hr
      intro π _ τ _
      exact_mod_cast (card_split (grow R.S R.prior π τ)).1
    _ ≤ _ := by
      linarith only [nextMean_holes_le hw hs hr]

/-- Average the one-step size estimate over the initial seed law.
Conditioning on the seeds identifies the successor doublon count
with its expectation in the original first growth. -/
lemma initialCost_next_card_le (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) :
    initialCost W X (nextMean W X (fun Q => (Q.S.card : ℝ))) ≤
      startMean W X (fun _ S => ((holes S).card : ℝ)) +
        3 * started W X (fun _ _ T => (doubles T).card) := by
  have he : started W X (fun _ _ T => (doubles T).card) =
      initialCost W X
        (nextMean W X (fun Q => ((doubles Q.S).card : ℝ))) := by
    simpa only [initialCost,future,nextMean] using
      started_config_eq_future_one hw hs ha (fun T => (doubles T).card)
  rw [he]
  unfold initialCost
  rw [← start_linear,← start_add]
  apply start_rule_mono hw hs ha
  intro S hS
  exact nextMean_card_le hw hs hS

/-! ## Single seeds and the path cost -/

/-- With zero pair rates the initial seed configuration has
zero expected doublon count. -/
lemma startMean_doubles_eq_zero_of_pair_eq_zero
    (hp : ∀ x y, W.seed.pair x y = 0) (X : Config A) :
    startMean W X (fun _ T => (doubles T).card) = 0 := by
  rw [startMean_doubles]
  simp [mean,hp]

/-- For single seeds the initial holes contribute exactly the weighted
mark count. The first-growth doublons contribute three copies of the
path cost under the first-component identity. -/
lemma initialCost_next_card_le_path (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X)
    (hp : ∀ x y, W.seed.pair x y = 0)
    (hd : started W X (fun _ _ T => (doubles T).card) =
      pathCost W X W.seed.single) :
    initialCost W X (nextMean W X (fun Q => (Q.S.card : ℝ))) ≤
      count W X W.seed.single + 3 * pathCost W X W.seed.single := by
  have h := initialCost_next_card_le hw hs ha
  rwa [startMean_holes,startMean_doubles_eq_zero_of_pair_eq_zero hp X,
    zero_add,hd] at h

/-- First-growth hit budget for Proposition 5.3 and Lemma 5.2.
The comparison of unhit seed laws costs two factors of the local
comparison constant. The remaining size estimate uses only the
single-mark count and the first-component path cost. -/
theorem seed_sum_path (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hp : ∀ x y, W.seed.pair x y = 0)
    (hc : 0 < C) (hk : 0 < K) (hl : ∀ Y, allowed Y → LocalBound W dist r K Y)
    (hi : InsertBound W dist r C X)
    (hd : started W X (fun _ _ T => (doubles T).card) = pathCost W X W.seed.single) :
    (∑ B ∈ additions dist r X, meetAfter W (X ∪ B) B) ≤
      (C + 3*K^2*C) * (pathCost W X W.seed.single + count W X W.seed.single) := by
  have hb (x : A) : W.seed.base x = 0 := hp x x
  have hbase : (∑ x, W.seed.base x) = 0 :=
    Finset.sum_eq_zero fun x _ => hb x
  have hz := startMean_doubles_eq_zero_of_pair_eq_zero hp X
  have hpath : 0 ≤ pathCost W X W.seed.single :=
    pathCost_nonnegative W X (fun π => (weight_pos W hw hs X false π).le)
      W.seed.single (fun x => (hs.1 x).1)
  have hcount : count W X W.seed.single ≤
      pathCost W X W.seed.single + count W X W.seed.single :=
    le_add_of_nonneg_left hpath
  have hsize : initialCost W X (nextMean W X (fun Q => (Q.S.card : ℝ))) ≤
      3 * (pathCost W X W.seed.single + count W X W.seed.single) := by
    linarith only [initialCost_next_card_le_path hw hs ha hp hd,
      count_single_nonneg hw hs X]
  refine (seedHit_sum hw hs ha hi (sq_nonneg K)
    (fun _ hB => seed_unhit hw hs hk hl hB ha)).trans ?_
  rw [hbase,hz]
  simp only [hb,mul_zero,zero_add,add_zero]
  refine (add_le_add (mul_le_mul_of_nonneg_left hcount hc.le)
    (mul_le_mul_of_nonneg_left hsize (mul_nonneg (sq_nonneg K) hc.le))).trans_eq ?_
  ring

end FromZero.Match
