-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ChangeBounds
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- All four affinity estimates of Lemma 3.3 with a common constant.
The two bounds for moves hold with the smaller of the two costs. -/
theorem change_law : FromZero.lemma_3_3 := by
  intro d r hr C₁ hC
  obtain ⟨K,hk,hl⟩ := local_law d r hr C₁ hC
  let A := startFactor d r C₁
  let B := 2*(moveConst d r ^ 2)^2
  let C := 2*K+1
  let D := 2*(max 1 K)^2
  let J := max (max A B) (max C D)
  have hA : A ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have hB : B ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  have hC' : C ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hD : D ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have hJ : 0 < J := lt_of_lt_of_le (by unfold C; positivity) hC'
  refine ⟨J,hJ,?_⟩
  intro L inst s κ hs X ha
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  constructor
  · intro u z hm
    have ha' := (allowed_image_move u z).mpr ha
    constructor
    · exact (start_move_loss hC hs ha hm).trans (mul_le_mul_of_nonneg_right hA
        (le_min (penaltyStart_nonnegative hw hs.1 ha κ u)
          (penaltyStart_nonnegative hw hs.1 ha' κ (u.1,z))))
    intro R hR
    exact (step_move_loss hs.1 hm hR).trans (mul_le_mul_of_nonneg_right hB
      (le_min (active_nonnegative hw hs.1 X R u)
        (active_nonnegative hw hs.1 (X.image (move u z)) (moveRule R u z) (u.1,z))))
  intro S hb
  have hlocal := hl L s κ hs
  constructor
  · exact (start_add_loss hw hs.1 ha hk (hlocal X ha) hb).trans
      (mul_le_mul_of_nonneg_right hC'
        (meetAfter_nonnegative hw hs.1 (allowed_union ha hb.1 hb.2.2.1) S))
  intro R hR
  exact (step_add_loss hw hs.1 hk hlocal hb hR).trans (mul_le_mul_of_nonneg_right hD
    (twoStep_nonnegative hw hs.1 (X ∪ S) R _ (fun _ _ _ _ _ => ind_nonnegative _)))

end FromZero.Match
