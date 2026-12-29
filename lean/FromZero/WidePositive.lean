-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideCharges
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent.PlanarCost
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open JointState HotCubes CellSurface
lemma wide_terms {L p l q kc : ℕ} [NeZero L] [NeZero p] {R w ς ζ θ : ℝ}
    {κ : Type} [Fintype κ] (K : Cells .d2 L R w) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : Family κ L) (Q : Sites .d2 L) (hw : 0 < w) :
    0 ≤ R^2 * stripSum ς ζ R kc P I (cube q Q) f ∧
      0 ≤ drawBad p l q K θ P I f Q ∧ 0 ≤ drawEmpty p l q K θ P I f Q := by
  refine ⟨mul_nonneg (sq_nonneg _) (stripSum_nn ..),?_,?_⟩
  · unfold drawBad
    split
    · exact cubeB_nonneg _ (fun _ => nsqSide_nonneg _) _ _ _ _ _ _
    exact le_rfl
  unfold drawEmpty
  split
  · exact cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw.le _ _ _ _ _ _
  exact le_rfl

lemma charges_nonneg {L p l q kc : ℕ} [NeZero L] [NeZero p] {R w ς ζ θ a b c : ℝ}
    {κ κ' : Type} [Fintype κ] [Fintype κ'] (K : Cells .d2 L R w)
    (P P' : PartDraw .d2 L p l) (O I J : Region .d2 L) (f : Family κ L) (g : Family κ' L)
    (hw : 0 < w) (hr : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ firstCharge p l q kc K ς ζ θ a c b P O I f + secondCharge p l q kc K ς ζ θ c b P' O J g := by
  have hs : 0 ≤ (q:ℝ)/R := by positivity
  refine add_nonneg (Finset.sum_nonneg fun Q _ => ?_) (Finset.sum_nonneg fun Q _ => ?_)
  · obtain ⟨hu,hv,hz⟩ := wide_terms (q := q) (kc := kc) (ς := ς) (ζ := ζ) (θ := θ) K P I f Q hw
    unfold hotCharge
    split <;> positivity
  obtain ⟨hu,hv,hz⟩ := wide_terms (q := q) (kc := kc) (ς := ς) (ζ := ζ) (θ := θ) K P' J g Q hw
  unfold coldCharge
  positivity

end ExactHubbard.Coherent.PlanarCost
