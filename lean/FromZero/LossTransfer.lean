-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepTilt
public import FromZero.MovedGraph
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X Y : Config A} {R R' : Rule A} {C : ℝ}

omit [Fintype A] in
lemma sum_moved (X : Config A) (u : Defect A) (z : A) (f : Config A → ℝ) :
    ∑ T ∈ X.powerset, f (T.image (move u z)) =
      ∑ T ∈ (X.image (move u z)).powerset, f T := by
  refine Finset.sum_nbij' (fun T => T.image (move u z)) (fun T => T.image (move u z))
    (fun T h => Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp h)))
    ?_ (fun T _ => image_move_involutive T u z) (fun T _ => image_move_involutive T u z)
    (fun _ _ => rfl)
  intro T hT
  apply Finset.mem_powerset.mpr
  have h := Finset.image_subset_image (f := move u z) (Finset.mem_powerset.mp hT)
  rwa [image_move_involutive] at h

omit [Fintype A] in
lemma move_rule_cancel (R : Rule A) (u : Defect A) (z : A) :
    moveRule (moveRule R u z) (u.1,z) u.2 = R := by
  rcases R with ⟨S,V₀,a,b⟩
  simp only [moveRule,move_swap,image_move_involutive]

omit [Fintype A] in
lemma loss_reverse (X : Config A) (u : Defect A) (z : A) (p q : Config A → ℝ) :
    loss (X.image (move u z)) (fun T => T.image (move (u.1,z) u.2)) q p =
      loss X (fun T => T.image (move u z)) p q := by
  rw [loss,loss,move_swap,← sum_moved X u z]
  simp only [image_move_involutive]
  apply congrArg (fun r : ℝ => 1-r)
  exact Finset.sum_congr rfl fun T _ => congrArg Real.sqrt (mul_comm _ _)

lemma step_moved_sum (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (u : Defect A) (z : A) (g : Config A → ℝ) :
    (∑ T ∈ X.powerset, stepProb W (X.image (move u z)) (moveRule R u z)
      (T.image (move u z)) * g T) =
    stepMean W (X.image (move u z)) (moveRule R u z) (fun _ _ T => g (T.image (move u z))) := by
  rw [← step_prob_sum hw hs (move_rule_valid hr u z),← sum_moved X u z]
  simp only [image_move_involutive]

theorem loss_of_move_bound (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (u : Defect A) (z : A)
    (h : ∀ g : Config A → ℝ, (∀ T, |g T| ≤ 1) →
      stepMean W X R (fun _ _ T => g T) -
      stepMean W (X.image (move u z)) (moveRule R u z) (fun _ _ T => g (T.image (move u z))) ≤ C) :
    loss X (fun T => T.image (move u z)) (stepProb W X R)
      (stepProb W (X.image (move u z)) (moveRule R u z)) ≤ C := by
  apply affinity_loss_le _ (stepProb_nonneg hw hs hr)
    (stepProb_nonneg hw hs (move_rule_valid hr u z)) (stepProb_total hw hs hr)
  intro g hg
  rw [step_prob_sum hw hs hr,step_moved_sum hw hs hr u z g]
  exact h g fun T => by rw [abs_of_nonneg (hg T).1]; exact (hg T).2

omit [Fintype A] in
lemma sum_trim (hXY : X ⊆ Y) (p g : Config A → ℝ) :
    (∑ T ∈ X.powerset, p T * g T) =
      ∑ T ∈ Y.powerset, p T * (if T ⊆ X then g T else 0) := by
  refine Eq.trans ?_ (Finset.sum_subset (show X.powerset ⊆ Y.powerset from
    fun _ hT => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans hXY)) ?_)
  · exact Finset.sum_congr rfl fun T hT => by simp [Finset.mem_powerset.mp hT]
  intro T _ hT
  simp [show ¬ T ⊆ X from fun h => hT (Finset.mem_powerset.mpr h)]

theorem loss_of_add_bound (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (hr' : R.valid Y) (hXY : X ⊆ Y)
    (h : ∀ g : Config A → ℝ, (∀ T, |g T| ≤ 1) →
      stepMean W Y R (fun _ _ T => g T) - stepMean W X R (fun _ _ T => g T) ≤ C) :
    loss X id (stepProb W X R) (stepProb W Y R) ≤ C := by
  apply affinity_loss_le _ (stepProb_nonneg hw hs hr)
    (stepProb_nonneg hw hs hr') (stepProb_total hw hs hr)
  intro g hg
  let f := fun T : Config A => if T ⊆ X then g T else 0
  have hf (T : Config A) : |(-1:ℝ) * f T| ≤ 1 := by
    simp only [neg_one_mul,abs_neg,f]
    split
    · rw [abs_of_nonneg (hg T).1]
      exact (hg T).2
    norm_num
  have he := h _ hf
  rw [step_factor,step_factor,← step_prob_sum hw hs hr',← step_prob_sum hw hs hr] at he
  have h₁ : (∑ T ∈ X.powerset, stepProb W X R T * g T) =
      ∑ T ∈ X.powerset, stepProb W X R T * f T :=
    Finset.sum_congr rfl fun T hT => by simp only [f,ite_eq_left (Finset.mem_powerset.mp hT)]
  dsimp only [id]
  rw [h₁,sum_trim hXY (stepProb W Y R) g]
  simpa only [f,neg_one_mul,neg_sub_neg] using he

end FromZero.Match
