-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.UniformPrices
public import FixedU.RefAverage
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

open FixedU.Marginal FixedU.Marginal.Reference FixedU.Marginal.RefCells
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
open Join GluePrice FromZero.Patch

variable {C C₀ b w ς ζ τ η η' C₂ : ℝ}

set_option maxHeartbeats 2200000 in
theorem cubic_budget (D₀ : FromZero.Setup) (hb : 0 < b) (hw : 24 ≤ w)
    (hs : 0 < ς) (hs' : ς < 1) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hzw : ζ*w ≤ 1/100) (hC : 0 ≤ C) :
    ∃ η₀ δ : ℝ, 0 < η₀ ∧ 0 < δ ∧
    ∀ {η' η C₂ τ : ℝ}, 0 < η' → η' ≤ η₀ → 2*η' < rhoStarConst .d3 →
    0 < η → 2*η ≤ cellsEta0 .d3 w η' → η ≤ b * rhoStarConst .d3 / 2 → 0 ≤ C₂ →
    ∀ hτ : 0 < τ, ∀ᶠ R : ℝ in atTop,
    let l := Exterior.side R
    ∀ {L q m k j : ℕ} [NeZero L] {U p m₀ : ℝ} {Z : FromZero.Potential .d3 L},
      TrialData D₀ Z U m₀ p → IsEvenTorusSize L → 300000 ≤ U →
      R = polaronR .d3 U →
    ∀ {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
      (_hg : IsLocalGauge (torusGraph 3 L) g) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t)),
    let μ := adjusted .d3 D₀ U m₀
    |μ-kappaConst .d3| ≤ δ →
    ∀ (_D : DrawScales .d3 L q l R w ς ζ η' μ (dyadicCutoff ς ζ R))
      (hq : 2 ≤ q) (hp : CellParams L m l) (K K' : Cells .d3 L R w) (_G : WeakExchange.Grid .d3 L q),
      K'.k ∣ q → K'.offset = 0 → CorrectPeriod R (ς*ζ) q →
    ∀ (S : Region .d3 L), S ⊆ corners .d3 L q →
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq m l O
    let hv := validCellParams_iff_cellParams.mpr hp
    O.Nonempty → Oᶜ.Nonempty →
    ∀ {f f' : Ensemble .d3 L} {ψ : Recorded .d3 L k} {φ : Recorded .d3 L j},
    f.RecordedBy ψ → SectorMixture (projectedFamily ψ g) → f'.RecordedBy φ →
    ∀ {M ξ W : ℝ}, 0 ≤ M → 0 ≤ ξ → 0 ≤ W →
    seaBulkDefect .d3 L R μ + 2*(D₀.C/U) + p ≤ M →
    ReferenceBound Z U m₀ p ξ W f' →
    load R Finset.univ g (numbered φ) ≤ C * vol .d3 R (Finset.univ : Region .d3 L) →
    let Y := amplitudes g ψ.ψ
    let F := ensemble g hu (numbered φ)
    ∀ n : ℝ, (1-9*b) * rhoStarConst .d3 ≤ n →
      (∀ X : Region .d3 L, (Outside.unifSiteLaw .d3 L).mean (fun t => occupation .d3 X (F t)) =
        vol .d3 R X * n) →
    surfaceMean q O (badFraction hv hτ q K' η F) ≤ RefCells.tolerance .d3 w b η ς ζ →
    let a := Cube.hotRate .d3 D₀.C₀
    let c := Cube.coldRate .d3
    let H := totalBadFactor .d3 w ς ζ 24;
    -p * ρ.mean (vol .d3 R) - ξ * volume .d3 U L ≤
      ρ.mean (denseSide Z U m₀ f) +
      samples .d3 * (firstPrice q R w (Cube.areaRate a c ς C₂) (c*Cube.emptyRate .d3)
        (Cube.defectRate a c H ς w η) O (recordEmpty hv hτ q K η Y)
        (fun z => recordBeta hv hτ q K η Y z + Cube.surplus R C₂ q Y z) +
        (stripRate ς C / w + areaCharge .d3 w b) * area q R O) +
      (walls .d3 D₀.C₀ W / R + M * shellCoeff .d3 * w) * area q R O := by
  obtain ⟨e,δ,R₀,he,hδ,hR₀,h⟩ := numbered_average .d3 hw hs hs' hz hzw
  refine ⟨e,δ,he,hδ,?_⟩
  intro η' η C₂ τ he' hle he'' hη hη' hb' h₂ hτ
  have hw' : ζ < 1/w := (lt_div_iff₀ (by linarith : 0 < w)).mpr (by linarith only [hzw])
  filter_upwards [Reference.surface_bound hb hb' hτ hs hpath hshell hz
    (by linarith : 8 ≤ w) hw' h₂ he' he'' hη hη' hC (le_refl 1) D₀.C₀,
    eventually_ge_atTop R₀] with R href hR
  intro l L q m k j _ U p m₀ Z hA ht hU hr g u hg hu μ hμ D hq hp K K'
    G hk hoff hper S hS O ρ hv ho ho' f f' ψ φ hf hsψ hf' M ξ W hM hξ hW hcap hφ hload Y F n hn hocc hbad a c H
  have hi := h hR hle hA ht hU hg hr hμ D K K' hq hp S hS ho ho'
    hf hsψ hf' hτ hu hM hξ hW hcap hφ
  have hn' := D.nonempty hp hS ho ho'
  have hprice := href hg hu ψ (numbered φ) hq hp K K' G hk hoff D hS hper
    hload n hn hocc hbad ho hn'
  exact hi.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((price_uniform hq hp K K' O D₀.C₀ ς ζ η' τ
    hg.sq_one hu ψ (numbered φ) hn' (by linarith only [hR₀,hR]) ((div_le_one (by linarith only [hU] : 0 < U)).mpr hA.applies.1)).trans
      hprice) (by unfold samples; positivity))) le_rfl)

end ExactHubbard.Coherent
