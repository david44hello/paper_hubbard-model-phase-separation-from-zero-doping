-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedFee
public import FromZero.SeedLinear
public import FromZero.MovedPicks
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X : Config A} {W : Weights A} {u : Defect A} {z : A}
    {K κ C : ℝ} {w : Pairs A → ℝ}

lemma charge_positive (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (u : Defect A) :
    0 ≤ startActive W X u ∧ 0 ≤ mean W X false (markFee W.seed u X) := by
  have h₁ := fun π => (weight_pos W hw hs X false π).le
  exact ⟨(mean_nonnegative W X h₁ _ (fun π => (fee_nonnegative hs X u π).1)).trans
      (pairFee_le_active hw hs ha u),
    mean_nonnegative W X h₁ _ (fun π => (fee_nonnegative hs X u π).2)⟩

theorem loss_to_tilt (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hr : LocalRatio W X {u} false K w) :
    affLoss X.powerset (startProb W X) (tiltedStart W X w) ≤
      2*K * startActive W X u := by
  apply affinity_loss_le id (startProb_nonneg hw hs ha) (tilted_nonnegative hw hs ha hr)
    (startProb_total hw hs ha)
  intro g hg
  dsimp only [id]
  rw [startProb_sum,tiltedStart_sum,startActive,← seedSignal_move]
  exact seed_ratio_bound hw hs ha hr (detects_single hr.2.2) g
    (fun S => by rw [abs_of_nonneg (hg S).1]; exact (hg S).2) (dropMean_swap W _ _)

theorem tilt_to_move (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hr : LocalRatio W X {u} false K w)
    (he : ∀ g : Pairs A → ℝ, mean W (X.image (move u z)) false g =
      mean W X false (fun π => w π * g (movePairs u z π)))
    (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hfee : ∀ π, Valid X π → pickChange W X u z π ≤ C * pairFee W.seed u π +
      2*κ^2 * markFee W.seed u X π) :
    affLoss X.powerset (tiltedStart W X w)
      (fun T => startProb W (X.image (move u z)) (T.image (move u z))) ≤
      K * (C * startActive W X u + 2*κ^2 * mean W X false (markFee W.seed u X)) := by
  refine (pick_mixture hw hs hr he).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pairFee_le_active hw hs ha u) hc) le_rfl) hk)
  rw [← mean_mul,← mean_mul,← mean_add,← mean_mul]
  refine mean_mono_valid W hw hs ha false fun π hπ => ?_
  obtain ⟨hp,hm⟩ := fee_nonnegative hs X u π
  obtain ⟨hw₁,hw₂⟩ := hr.2.1 π hπ
  exact (mul_le_mul_of_nonneg_left (hfee π hπ) hw₁).trans
    (mul_le_mul_of_nonneg_right hw₂ (add_nonneg (mul_nonneg hc hp)
      (mul_nonneg (by positivity) hm)))

theorem move_mixture (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hr : LocalRatio W X {u} false K w)
    (he : ∀ g : Pairs A → ℝ, mean W (X.image (move u z)) false g =
      mean W X false (fun π => w π * g (movePairs u z π)))
    (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hfee : ∀ π, Valid X π → pickChange W X u z π ≤ C * pairFee W.seed u π +
      2*κ^2 * markFee W.seed u X π) :
    loss X (fun T => T.image (move u z)) (startProb W X) (startProb W (X.image (move u z))) ≤
      (4*K+2*K*C)*penaltyStart W X κ u := by
  have ha' := (allowed_image_move u z).mpr ha
  have h₁ := startProb_nonneg hw hs ha'
  have h₂ := (sum_moved X u z (startProb W (X.image (move u z)))).trans
    (startProb_total hw hs ha')
  refine (affLoss_triangle X.powerset (startProb W X) (tiltedStart W X w)
    (fun S => startProb W (X.image (move u z)) (S.image (move u z)))
    (fun _ _ => startProb_nonneg hw hs ha _) (fun _ _ => tilted_nonnegative hw hs ha hr _)
    (fun _ _ => h₁ _) (startProb_total hw hs ha) (tilted_total hr) h₂).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (loss_to_tilt hw hs ha hr) (by norm_num))
    (mul_le_mul_of_nonneg_left (tilt_to_move hw hs ha hr he hc hk hfee) (by norm_num))).trans ?_
  rw [penaltyStart_eq]
  linarith only [mul_nonneg (mul_nonneg hk hc)
    (mul_nonneg (sq_nonneg κ) (charge_positive hw hs ha u).2)]

end FromZero.Match
