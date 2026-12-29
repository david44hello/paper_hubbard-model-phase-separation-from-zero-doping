-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ClipCompare
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open HubbardTexture (sq2)
open WeakExchange.Geometry Join Restore
variable {d : Dim} {L l : ℕ} [NeZero L] {U p μ : ℝ} {D₀ : FromZero.Setup}
  {Z : FromZero.Potential d L} {g : TJConf (V d L) → ℝ} {f f' : Ensemble d L}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

def hotMean (s : Side I τ P ι κ) (r : Side B τ P' ι' κ')
    (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w) {u : Spinor} (hu : sq2 u = 1)
    (sep : JointState.Separated R w I B) (q l : ℕ) (H : Region d L) (m : ℝ) :=
  let C := A.collar K K' s r hu (SpinScales.gap_of_separated s r sep)
  let X := JointHotCut.forced C K q H
  ∫ ω, JointHotCut.leftCost X (hotBoundary d R q I H) ζ m (freeRate d l) ω ∂readMeasure I τ P ι

def hotArea (d : Dim) (C₀ ε : ℝ) :=
  clipCost d C₀ ε * hotSlabVolConst d * (4 * d.toNat)

set_option maxHeartbeats 2200000 in
theorem hot_draw (h : FromZero.Patch.TrialData D₀ Z U μ p)
    (hU : 300000 ≤ U)
    (hbip : Bipartite (torusGraph d.toNat L))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hR : R = polaronR d U)
    (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (s : Side I τ P ι κ) (r : Side B τ P' ι' κ')
    (hf : Records g f s.wave) (hf' : Records g f' r.wave)
    {u : Spinor} (hu : sq2 u = 1)
    (hl₁ : 1 ≤ l) (hsize : 2*l+2 ≤ L) (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₂ : SectorMixture r.wave)
    (hm : 0 ≤ FromZero.Patch.adjusted d D₀ U μ) (hRL : R ≤ L) (hwR : 64 ≤ w*R)
    (hwL : w*R ≤ 32*L) (sep : JointState.Separated R w I B)
    (hz : 4*ζ+1/R ≤ 1) (q : ℕ) (hq : 1 ≤ q) (h2q : 2*q < L) (h14 : 14*R ≤ q)
    (hpl : ∀ z : Sites d L, ∀ i, ((planes d I (cube q z) i).card:ℝ) ≤ 4*(d.toNat:ℝ))
    (H : Region d L) (E₀ : ℝ) (old new : JointHotCut.Output d L) :
    let m := FromZero.Patch.adjusted d D₀ U μ
    let C := A.collar K K' s r hu (SpinScales.gap_of_separated s r sep)
    JointHotCut.Modification C K q H m 0 old new →
    JointHotCut.interiorBoundary R m ζ I new ≤ surfaceEnergy d R m I s.wave + E₀ →
    FromZero.Patch.trialMargin D₀ U p I B ≤
      FromZero.Patch.box Z U μ f I + chargeEdge U f I +
      (FromZero.Patch.box Z U μ f' B + chargeEdge U f' B) +
        (E₀ + hotArea d D₀.C₀ (D₀.C/U) * ((q:ℝ)/R)^(d.toNat-1) * H.card +
          hotMean s r A K K' hu sep q l H m + sideMean r I B K' u ς η m kc l +
          bulkError R m I B + bondFee d R I B) := by
  intro m C hnew hi
  let S := hotBoundary d R q I H
  let V₀ := lostSites d R S I
  let X := hotMean s r A K K' hu sep q l H m
  let Y := sideMean r I B K' u ς η m kc l
  let E := E₀ + X + Y + bulkError R m I B + JointHotCut.wallCost R I B
  obtain ⟨_,_,hcost⟩ := JointHotCut.marginal C K q H m 0 hl₁ hsize hb hb' hτ h₂ hz hm hRL hwR hwL sep
    (JointHotCut.variation K q H A K' s r hu (SpinScales.gap_of_separated s r sep) hwR) hnew
  have hE : surfaceEnergy d R m Finset.univ new ≤
      surfaceEnergy d R m I s.wave + surfaceEnergy d R m B r.wave + E := by
    change surfaceEnergy d R m Finset.univ new ≤ JointHotCut.interiorBoundary R m ζ I new +
      surfaceEnergy d R m B r.wave + X + Y + bulkError R m I B + JointHotCut.wallCost R I B at hcost
    unfold E
    linarith only [hi,hcost]
  have hu' : 0 < U := by linarith only [hU]
  have hε : 0 ≤ D₀.C/U := div_nonneg (by linarith only [D₀.hu]) hu'.le
  have hμ : 0 ≤ μ := by
    have hp := polaronR_pos d hu'
    have hz : 0 ≤ FromZero.Patch.localRate d D₀.C₀ / polaronR d U^d.toNat := by
      have := D₀.hc
      unfold FromZero.Patch.localRate
      positivity
    unfold FromZero.Patch.adjusted at hm
    exact hz.trans (sub_nonneg.mp hm)
  have hc := clip_compare ((JointHotCut.forced C K q H).glue m) h hU (by omega) A.hR hμ hbip hg
    (f := f) (f' := f') hf hf' hR hτ () S new hnew.resolves hnew.realFirst hnew.realSecond E hE
  have hv : vol d R V₀ ≤ hotSlabVolConst d * (4*d.toNat) * ((q:ℝ)/R)^(d.toNat-1) * H.card :=
    lostSites_hotBoundary_vol_le hq (by omega) h2q A.hR h14 hpl H
  have hvol : regionVol (d := d) U V₀ = vol d R V₀ := by rw [hR]; rfl
  have hp := mul_le_mul_of_nonneg_left (hvol.trans_le hv) (clipCost_nn d D₀.hc.le hε)
  apply hc.trans
  apply add_le_add_right
  apply (add_le_add_right hp E).trans_eq
  unfold E X Y hotArea JointHotCut.wallCost bondFee
  ring

end ExactHubbard.Coherent
