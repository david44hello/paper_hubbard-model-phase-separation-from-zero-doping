-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MoveRatio
public import FromZero.LossTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {L r : ℕ} [NeZero L] {s : Seeds (V d L)}
    {X : Config (V d L)} {u : Defect (V d L)} {z : V d L} {R : Rule (V d L)}

theorem step_move_forward (hs : s.bounded) (hm : nearMove (distance (d := d)) r X u z)
    (hr : R.valid X) :
    let W := law (d := d) s
    loss X (fun T => T.image (move u z)) (stepProb W X R)
      (stepProb W (X.image (move u z)) (moveRule R u z)) ≤
        2*(moveConst d r ^ 2)^2 * active W X R u := by
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  obtain ⟨w,hw₁,h₁⟩ := move_ratio hs hm R.a _ Finset.sdiff_subset hr.2.2.1
  obtain ⟨v,hw₂,h₂⟩ := move_ratio hs hm R.b _ Finset.sdiff_subset hr.2.2.2
  have hk : 1 ≤ moveConst d r ^ 2 := by
    apply one_le_pow₀
    unfold moveConst
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg r)))
  apply loss_of_move_bound hw hs hr u z
  intro g hg
  have he : stepMean W (X.image (move u z)) (moveRule R u z)
      (fun _ _ T => g (T.image (move u z))) =
      stepMean W X R (fun π τ T => w π * (v τ * g T)) := by
    simp only [stepMean,moveRule,← Finset.image_sdiff _ _ (move_injective u z)]
    rw [h₁]
    refine mean_congr_valid W _ _ fun π _ => ?_
    rw [h₂,← mean_pull]
    refine mean_congr_valid W _ _ fun τ _ => ?_
    rw [move_grow,image_move_involutive]
  rw [he,← step_signal_move]
  exact step_tilt hw hs hr hw₁ hw₂ (detects_single hw₁.2.2)
    (detects_single hw₂.2.2) hk g hg

theorem step_move_loss (hs : s.bounded) (hm : nearMove (distance (d := d)) r X u z)
    (hr : R.valid X) :
    let W := law (d := d) s
    loss X (fun T => T.image (move u z)) (stepProb W X R)
      (stepProb W (X.image (move u z)) (moveRule R u z)) ≤
        2*(moveConst d r ^ 2)^2 * min (active W X R u)
          (active W (X.image (move u z)) (moveRule R u z) (u.1,z)) := by
  let W := law (d := d) s
  have hrev := step_move_forward hs (nearMove_symm distance_comm hm) (move_rule_valid hr u z)
  have he : (X.image (move u z)).image (move (u.1,z) u.2) = X := by
    rw [move_swap,image_move_involutive]
  dsimp only at hrev ⊢
  rw [he,move_rule_cancel,loss_reverse] at hrev
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (step_move_forward hs hm hr) hrev

end FromZero.Match
