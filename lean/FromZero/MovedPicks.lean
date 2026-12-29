-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MovingSeeds
public import FromZero.MoveRatio
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X : Config A} {W : Weights A} {u : Defect A} {z : A}
    {K : ℝ} {w : Pairs A → ℝ}

def picked (W : Weights A) (X : Config A) (π : Pairs A) :=
  pickProb X π (fun p => W.seed.pair p.1 p.2) W.seed.single

def pickedMove (W : Weights A) (X : Config A) (u : Defect A) (z : A) (π : Pairs A) :=
  pickProb X π (movedPairRate W.seed u z) (movedMarkRate W.seed u z)

def pickChange (W : Weights A) (X : Config A) (u : Defect A) (z : A) (π : Pairs A) :=
  affLoss X.powerset (picked W X π) (pickedMove W X u z π)

theorem pick_change_bound {dist : A → A → ℝ} {n r : ℕ} {C κ : ℝ}
    (hn : ∀ x y, 0 ≤ dist x y) (hd : ∀ x, dist x x = 0)
    (hs : W.seed.good n r dist C κ) (hc : 0 < C)
    (hm : nearMove dist r X u z) {π : Pairs A} (hπ : Valid X π) :
    pickChange W X u z π ≤ pairFactor n r C * pairFee W.seed u π +
      2*κ^2 * markFee W.seed u X π := by
  refine (pick_loss (p := fun p => W.seed.pair p.1 p.2) (m := W.seed.single)
    (p' := movedPairRate W.seed u z) (m' := movedMarkRate W.seed u z)
    hπ (fun p => hs.1.2 p.1 p.2) hs.1.1
    (fun p => hs.1.2 (movePair u z p).1 (movePair u z p).2)
    (fun x => hs.1.1 (moveSite u z false x))).trans ?_
  exact add_le_add (pair_change hn hd hs hc hm hπ) (mark_change hs hm π)

lemma start_moved (W : Weights A) (X : Config A) (u : Defect A) (z : A)
    (w : Pairs A → ℝ)
    (he : ∀ g : Pairs A → ℝ, mean W (X.image (move u z)) false g =
      mean W X false (fun π => w π * g (movePairs u z π))) (T : Config A) :
    startProb W (X.image (move u z)) (T.image (move u z)) =
      mean W X false (fun π => w π * pickedMove W X u z π T) := by
  let g := fun S : Config A => ind (S = T)
  have hh (S : Config A) : ind (S = T.image (move u z)) = g (S.image (move u z)) := by
    apply congrArg ind
    apply propext
    constructor
    · rintro rfl
      exact image_move_involutive _ _ _
    intro h
    rw [← h,image_move_involutive]
  rw [startProb,startMean_eq_mean_pick,he]
  simp_rw [hh,pick_move]
  rfl

theorem pick_mixture (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : LocalRatio W X {u} false K w)
    (he : ∀ g : Pairs A → ℝ, mean W (X.image (move u z)) false g =
      mean W X false (fun π => w π * g (movePairs u z π))) :
    affLoss X.powerset (tiltedStart W X w)
      (fun T => startProb W (X.image (move u z)) (T.image (move u z))) ≤
      mean W X false (fun π => w π * pickChange W X u z π) := by
  let a := fun π => massAt W X false π * w π
  have ha : ∀ π ∈ matchings X, 0 ≤ a π := fun π hπ =>
    mul_nonneg (massAt_nonneg hw hs _ _ _) (hr.2.1 π (Finset.mem_filter.mp hπ).2).1
  have ht : ∑ π ∈ matchings X, a π = 1 := (mean_by_mass W X false w).symm.trans hr.1
  have h₁ (π : Pairs A) (_ : π ∈ matchings X) (T : Config A) (_ : T ∈ X.powerset) :
      0 ≤ picked W X π T := seedAvg_prob_nonneg hs X π T
  have h₂ (π : Pairs A) (_ : π ∈ matchings X) (T : Config A) (_ : T ∈ X.powerset) :
      0 ≤ pickedMove W X u z π T :=
    pickProb_nonneg X π (p := movedPairRate W.seed u z) (m := movedMarkRate W.seed u z)
      (fun p => hs.2 (movePair u z p).1 (movePair u z p).2)
      (fun x => hs.1 (moveSite u z false x)) T
  have hb := affLoss_mix (matchings X) X.powerset a (picked W X) (pickedMove W X u z)
    ha ht h₁ h₂
  have h₃ : tiltedStart W X w = fun T =>
      ∑ π ∈ matchings X, a π * picked W X π T := by
    funext T
    rw [tiltedStart,mean_by_mass]
    simp only [a,mul_assoc]
    rfl
  rw [h₃]
  simp_rw [start_moved W X u z w he,mean_by_mass,← mul_assoc]
  exact hb

end FromZero.Match
