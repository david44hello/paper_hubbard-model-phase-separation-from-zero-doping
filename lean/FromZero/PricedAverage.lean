-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PeriodicPrice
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
variable {d : Dim} {L l : ℕ} [NeZero L] {U C₀ ε p a₀ D : ℝ}
  {Z : Interaction d} {g : TJConf (V d L) → ℝ} {f f' : Ensemble d L}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B W : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open FullCharge GlueAverage CellSurface GluePrice
open FromZero.Patch
variable {q b n j : ℕ} {μ : ℝ} {O : Region d L} {a : V d L → Occupation d L → ℝ}

set_option maxHeartbeats 2400000 in
/-- Both surface laws and the reference translations are averaged.
The price uses only recorded projected states. -/
theorem numbered_average (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
    ∀ {L q b l n j : ℕ} [NeZero L] {R U m p η τ : ℝ} {D₀ : FromZero.Setup},
      R₀ ≤ R → η ≤ η₀ →
    ∀ {Z : FromZero.Potential d L}, TrialData D₀ Z U m p →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g),
      R = polaronR d U →
    let μ := adjusted d D₀ U m
    |μ-kappaConst d| ≤ δ →
    ∀ (D : DrawScales d L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R))
      (K K' : Cells d L R w) (hq : 2 ≤ q) (hp : CellParams L b l)
      (S : Region d L) (hS : S ⊆ corners d L q),
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq b l O
    ∀ (ho : O.Nonempty) (ho' : Oᶜ.Nonempty) {f f' : Ensemble d L}
      {ψ : Recorded d L n} {φ : Recorded d L j},
    f.RecordedBy ψ → SectorMixture (projectedFamily ψ g) → f'.RecordedBy φ → 0 < τ →
    ∀ {a : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (a t))
      {M δ' W₀ : ℝ}, 0 ≤ M → 0 ≤ δ' → 0 ≤ W₀ →
    seaBulkDefect d L R μ + 2*(D₀.C/U) + p ≤ M →
    ReferenceBound Z U m p δ' W₀ f' →
    -p * ρ.mean (vol d R) - δ' * volume d U L ≤
      ρ.mean (denseSide Z U m f) +
      samples d * FixedU.Marginal.meanCharge hq hp K K' O D₀.C₀ (D₀.C/U) ς ζ η τ hg.sq_one hu ψ (numbered φ) (D.nonempty hp hS ho ho') +
      (walls d D₀.C₀ W₀ / R + M * shellCoeff d * w) * area q R O := by
  obtain ⟨e,δ,b₀,he,hδ,hb₀,h⟩ := Coherent.draw_bound d hw hς hs hζ hζw
  refine ⟨e,δ,b₀,he,hδ,hb₀,?_⟩
  intro L q b l n j _ R U m p η τ D₀ hR hη Z hA ht hU g hg hr μ
    hμ D K K' hq hp S hS O ρ ho ho' f f' ψ φ hf hsψ hf' hτ a hu M δ' W₀ hM hδ' hW hcap hφ
  have hn := D.nonempty hp hS ho ho'
  let E (z : GlueAverage.Draw d L q b l) (t : V d L) :=
    drawCharge hp K K' O D₀.C₀ (D₀.C/U) ς ζ η τ (projected_unit hg.sq_one ψ)
      (projected_unit hg.sq_one (movedRecord (numbered φ) (hu t))) z (hn z).1 (hn z).2
  have hp' := FromZero.Patch.sampled_price (by linarith only [hb₀,hR] : 0 < R)
    (by linarith only [hw] : 0 < w) D₀.hc.le
    (div_nonneg (by linarith only [D₀.hu] : 0 ≤ D₀.C) (by linarith only [hU] : 0 ≤ U))
    hq hp K K' O ς ζ η τ hg.sq_one hu ψ (numbered φ) hn
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hp') le_rfl)
  refine FromZero.Patch.surface_average hA hr hq hp D.divides D.size D.spin.hR (by linarith only [hw])
    D.geometry.2.1 D.scale hS hδ' hφ E hW hM hcap ?_
  intro z hz t
  exact h hR hη hA ht hU hg hr hμ D K K' hq hp S hS
    (projected_unit hg.sq_one ψ) (projected_unit hg.sq_one (movedRecord (numbered φ) (hu t)))
    (records_fixed hf hsψ) (numbered_shift (hu t) hf' g) hτ
    hsψ (by rw [numbered_moved]; exact numbered_sectors _ _) z hz (hn z).1 (hn z).2

end ExactHubbard.Coherent
