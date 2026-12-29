-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DrawAverage
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open WeakExchange.Geometry Coherent JointState FullCharge CellSurface GluePrice
variable {I J O : Region d L} {R w ς τ ζ η : ℝ} {q l j kc : ℕ}
    {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma cube_price_nn (hr : 0 < R) (hw : 0 < w) (s : Side I τ P ι κ)
    (K : Cells d L R w) (q : ℕ) (η ς ζ : ℝ) (t : Sites d L) :
    0 ≤ cubePrice s K q η ς ζ 24 t := by
  have ha := totalAreaFactor_nonneg d (by norm_num : (0:ℝ) ≤ 24)
  have hb := totalBadFactor_pos d hw (by norm_num : (0:ℝ) ≤ 24) ς ζ
  have hc := FullKeepMany.shellFactor_pos (by norm_num : (0:ℝ) ≤ 24) d
  unfold cubePrice
  refine add_nonneg (add_nonneg (by positivity) (mul_nonneg hc.le ?_)) (mul_nonneg hb.le ?_)
  · exact cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw.le _ _ _ _ _ _
  · exact cubeB_nonneg _ (fun _ => nsqSide_nonneg _) _ _ _ _ _ _

lemma side_budget_nn (hr : 0 < R) (hw : 0 < w) (s : Side I τ P ι κ)
    (K : Cells d L R w) (O : Region d L) (ς ζ η : ℝ) (q kc : ℕ) :
    0 ≤ sideBudget s K O ς ζ η 24 q kc := by
  refine add_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => ?_))
    (Finset.sum_nonneg fun t _ => cube_price_nn hr hw s K q η ς ζ t)
  rw [← localStrip_univ]
  exact localStrip_nn ..

lemma cut_price_nn (hr : 0 < R) (hw : 0 < w) (s : Side I τ P ι κ)
    (K : Cells d L R w) (O H : Region d L) (ς ζ η : ℝ) (q : ℕ) :
    0 ≤ priceAfterCut s K O H ς ζ η q := by
  have ha := ForcedFull.totalHotFactor_nonneg d (by norm_num : (0:ℝ) ≤ 24)
  have hc := FullKeepMany.shellFactor_pos (by norm_num : (0:ℝ) ≤ 24) d
  refine add_nonneg (Finset.sum_nonneg fun t _ => ?_)
    (Finset.sum_nonneg fun t _ => cube_price_nn hr hw s K q η ς ζ t)
  unfold ForcedFull.hotCubePrice
  exact add_nonneg (by positivity)
    (mul_nonneg hc.le (cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw.le _ _ _ _ _ _))

lemma first_charge_nn (hr : 0 < R) (hw : 0 < w) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (s : Side I τ P ι κ) (K : Cells d L R w) (O : Region d L)
    (ς ζ η : ℝ) (q kc : ℕ) : 0 ≤ firstCharge s K O C ε ς ζ η q kc := by
  have ha := hotSlabVolConst_pos d
  have hb := hotUnitCubesConst_pos d
  have hK := clipCost_nn d hc he
  have hN := nearConst_nn d
  have hM := Sec1.kappaConst_pos d
  have hm : 0 ≤ manyBodyLostConst d (kappaConst d+1) := by
    unfold manyBodyLostConst
    positivity
  unfold firstCharge
  dsimp only
  refine add_nonneg (add_nonneg ?_ (mul_nonneg (sq_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => qCube_nn ..)))) (cut_price_nn hr hw ..)
  unfold JointHotCut.areaCost hotArea
  positivity

end FromZero.Patch
