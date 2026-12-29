-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MoveMixture
public import FromZero.StepMove
public import FromZero.StepAddition
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A} {X : Config A}
    {R : Rule A}

lemma twoStep_nonnegative (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (X : Config A) (R : Rule A)
    (f : Pairs A → Pairs A → Pairs A → Pairs A → Config A → ℝ)
    (hf : ∀ p r α β T, 0 ≤ f p r α β T) :
    0 ≤ twoStep W X R f := by
  have hh (r : Rule A) (g : Pairs A → Pairs A → Config A → ℝ)
      (hg : ∀ p q T, 0 ≤ g p q T) : 0 ≤ stepMean W X r g := by
    rw [step_sum]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (massAt_nonneg hw hs _ _ _) (massAt_nonneg hw hs _ _ _)) (hg _ _ _)
  unfold twoStep
  apply hh
  intro p r T
  exact div_nonneg (add_nonneg (hh _ _ (hf p r)) (hh _ _ (hf p r))) (by norm_num)

lemma active_nonnegative (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (X : Config A) (R : Rule A) (u : Defect A) : 0 ≤ active W X R u :=
  twoStep_nonnegative hw hs X R _ (fun _ _ _ _ _ => ind_nonnegative _)

lemma penaltyStart_nonnegative (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (κ : ℝ) (u : Defect A) : 0 ≤ penaltyStart W X κ u := by
  rw [penaltyStart_eq]
  have hh := charge_positive hw hs ha u
  exact add_nonneg hh.1 (mul_nonneg (sq_nonneg _) hh.2)

lemma meetAfter_nonnegative (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (B : Config A) : 0 ≤ meetAfter W X B := by
  rw [meetAfter,started,← startMean_const W (partition_pos W hw hs ha false) 0]
  apply start_mono hw hs ha
  intro π _ S _
  rw [← mean_const W (partition_pos W hw hs ha false) 0]
  exact mean_mono_valid W hw hs ha false fun _ _ => ind_nonnegative _

variable {d : Dim} {L r : ℕ} [NeZero L] {s : Seeds (V d L)}
    {C₁ κ : ℝ}

def startFactor (d : Dim) (r : ℕ) (C₁ : ℝ) :=
  4*(moveConst d r ^ 2) + 2*(moveConst d r ^ 2)*pairFactor d.toNat r C₁

theorem start_move_forward (hC : 0 < C₁) (hs : s.good d.toNat r (distance (d := d)) C₁ κ)
    {X : Config (V d L)} {u : Defect (V d L)} {z : V d L} (ha : allowed X)
    (hm : nearMove (distance (d := d)) r X u z) :
    let W := law (d := d) s
    loss X (fun T => T.image (move u z)) (startProb W X) (startProb W (X.image (move u z))) ≤
      startFactor d r C₁ * penaltyStart W X κ u := by
  obtain ⟨w,hw,he⟩ := move_ratio hs.1 hm false X (Finset.Subset.refl _) ha
  have hp : 0 ≤ pairFactor d.toNat r C₁ := by unfold pairFactor; positivity
  exact move_mixture (kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg)
    hs.1 ha hw he hp (sq_nonneg _) (fun _ hπ => pick_change_bound
      distance_nonneg distance_self hs hC hm hπ)

theorem start_move_loss (hC : 0 < C₁) (hs : s.good d.toNat r (distance (d := d)) C₁ κ)
    {X : Config (V d L)} {u : Defect (V d L)} {z : V d L} (ha : allowed X)
    (hm : nearMove (distance (d := d)) r X u z) :
    let W := law (d := d) s
    loss X (fun T => T.image (move u z)) (startProb W X) (startProb W (X.image (move u z))) ≤
      startFactor d r C₁ * min (penaltyStart W X κ u)
        (penaltyStart W (X.image (move u z)) κ (u.1,z)) := by
  have hh := start_move_forward hC hs ((allowed_image_move u z).mpr ha)
    (nearMove_symm distance_comm hm)
  have he : (X.image (move u z)).image (move (u.1,z) u.2) = X := by
    rw [move_swap,image_move_involutive]
  dsimp only at hh ⊢
  rw [he,loss_reverse] at hh
  have hp : 0 ≤ startFactor d r C₁ := by unfold startFactor pairFactor; positivity
  rw [mul_min_of_nonneg _ _ hp]
  exact le_min (start_move_forward hC hs ha hm) hh

end FromZero.Match
