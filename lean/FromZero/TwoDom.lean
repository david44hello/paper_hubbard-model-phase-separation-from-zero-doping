-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProof
public import FromZero.DiscountCover
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-- Nonnegativity holds for every rule, including rules obtained from
configurations outside the support of the preceding step. -/
lemma stepMean_nonnegative {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (X : Config A) (R : Rule A) (f : Pairs A → Pairs A → Config A → ℝ)
    (hf : ∀ p q T, 0 ≤ f p q T) :
    0 ≤ stepMean W X R f := by
  rw [step_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (massAt_nonneg hw hs _ _ _)
      (massAt_nonneg hw hs _ _ _)) (hf _ _ _)

/-- Relabeling commutes with either choice of successor rule. -/
lemma move_rule_next {A : Type} [DecidableEq A] (R : Rule A)
    (T : Config A) (i : Bool) (u : Defect A) (z : A) :
    moveRule (R.next T i) u z =
      (moveRule R u z).next (T.image (move u z)) i :=
  mapped_next (fun S : Config A => S.image (move u z)) R T i

/-- Domination of the joint law of both matchings and their growth.
Each deleted domain contributes one factor of `moveConst d r ^ 2`. -/
theorem step_move_dom {d : Dim} {L r : ℕ} [NeZero L] {s : Seeds (V d L)}
    {X : Config (V d L)} {u : Defect (V d L)} {z : V d L}
    {R : Rule (V d L)} (hs : s.bounded)
    (hm : nearMove (distance (d := d)) r X u z) (hr : R.valid X)
    (F : Pairs (V d L) → Pairs (V d L) → Config (V d L) → ℝ)
    (hF : ∀ p q T, 0 ≤ F p q T) :
    let W := law (d := d) s
    stepMean W (X.image (move u z)) (moveRule R u z) F ≤
      (moveConst d r ^ 2)^2 * stepMean W X R (fun p q T =>
        F (movePairs u z p) (movePairs u z q) (T.image (move u z))) := by
  intro W
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  obtain ⟨w,hw₁,h₁⟩ := move_ratio hs hm R.a _ Finset.sdiff_subset hr.2.2.1
  obtain ⟨v,hw₂,h₂⟩ := move_ratio hs hm R.b _ Finset.sdiff_subset hr.2.2.2
  have he : stepMean W (X.image (move u z)) (moveRule R u z) F =
      stepMean W X R (fun p q T => w p * (v q *
        F (movePairs u z p) (movePairs u z q) (T.image (move u z)))) := by
    simp only [stepMean,moveRule,← Finset.image_sdiff _ _ (move_injective u z)]
    rw [h₁]
    refine mean_congr_valid W _ _ fun p _ => ?_
    rw [h₂,← mean_pull]
    refine mean_congr_valid W _ _ fun q _ => ?_
    rw [move_grow]
  rw [he,← step_factor]
  apply step_mono hw hs hr
  intro p hp q hq
  have hp' := hw₁.2.1 p hp
  have hq' := hw₂.2.1 q hq
  have hpq : w p * v q ≤ (moveConst d r ^ 2)^2 := by
    rw [sq]
    exact mul_le_mul hp'.2 hq'.2 hq'.1 (sq_nonneg _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpq (hF _ _ _)

/-- Uniform domination of the two-step law under a single move.
The comparison applies to the full matching history and final growth.
Both successor rules incur the same second-step factor. -/
theorem two_dom (d : Dim) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), s.bounded →
    ∀ (X : Config (V d L)) (u : Defect (V d L)) (z : V d L),
      nearMove (distance (d := d)) r X u z →
    ∀ R : Rule (V d L), R.valid X →
    ∀ F : Pairs (V d L) → Pairs (V d L) → Pairs (V d L) →
        Pairs (V d L) → Config (V d L) → ℝ,
      (∀ p q a b T, 0 ≤ F p q a b T) →
      let W := law (d := d) s
      twoStep W (X.image (move u z)) (moveRule R u z) F ≤
        C * twoStep W X R (fun p q a b T => F (movePairs u z p) (movePairs u z q)
          (movePairs u z a) (movePairs u z b) (T.image (move u z))) := by
  let K := moveConst d r ^ 2
  have hk : 1 ≤ K := by
    unfold K
    apply one_le_pow₀
    unfold moveConst
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg r)))
  refine ⟨K^4,one_le_pow₀ hk,?_⟩
  intro L inst s hs X u z hm R hr F hF W
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  have hnn (p q : Pairs (V d L)) (S : Rule (V d L)) :
      0 ≤ stepMean W (X.image (move u z)) S (F p q) :=
    stepMean_nonnegative hw hs _ _ _ (hF p q)
  unfold twoStep
  refine le_trans (step_move_dom hs hm hr _ ?_) ?_
  · intro p q T
    exact div_nonneg (add_nonneg (hnn p q _) (hnn p q _)) (by norm_num)
  rw [show K^4 = K^2 * K^2 by ring,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
  rw [← step_factor]
  apply step_mono hw hs hr
  intro p hp q hq
  have hn := (grow_properties hr hp hq).2.2.2.2
  have hi (i : Bool) := step_move_dom hs hm (hn i)
    (F (movePairs u z p) (movePairs u z q))
    (hF (movePairs u z p) (movePairs u z q))
  simp only [move_rule_next] at hi
  rw [← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (hi true) (hi false)) (by norm_num)

end Match

end FromZero
