-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TrialElectron
public import ExactHubbard.ProjectedSurface
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface ExactHubbard ExactHubbard.Coherent
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open Join Leaf Restore MeasureTheory
variable {d : Dim} {L : ℕ} [NeZero L] {U m p : ℝ} {Z : Potential d L} {D₀ : Setup}
    {I J : SetOfSites d L} {f f' : Ensemble d L}
    {α β γ δ η ξ ι κ Ω Ψ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype η] [DecidableEq η]
    [Fintype ξ] [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {ν : Measure Ω} {ρ : Measure Ψ} [SFinite ν] [SFinite ρ]
    {u : Ω → ι → Occupation d L → Fock α} {v : Ψ → κ → Occupation d L → Fock β}
    {W : Ω × Ψ → Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ} {w : Ω × Ψ → Fock γ}

set_option maxHeartbeats 800000 in
/-- Only the charge-decomposed difference of projected surface
energies needs a measurable upper bound. -/
theorem surface_trial (h : TrialData D₀ Z U m p)
    (hg : Gap (d := d) I J)
    (hu : Represents ν I f u) (hv : Represents ρ J f' v)
    (hi : ∀ x, Carried I (u x)) (hj : ∀ y, Carried J (v y))
    (hW : ∀ z, (W z)ᴴ * W z = 1) (hw : ∀ z, ‖w z‖ = 1)
    (D : Ω × Ψ → Spins (I ∪ J) δ ξ) (hs : ∀ z, NoInterior (I ∪ J) (D z))
    {g : TJConf (V d L) → ℝ} (hgauge : IsLocalGauge (torusGraph d.toNat L) g) (hL : 4 ≤ L)
    {b : Ω × Ψ → ℝ} (hb : Integrable b (ν.prod ρ))
    (hcap : ∀ᵐ z ∂ν.prod ρ,
      measuredSurface (W z) (w z) (D z) (split (d := d) I (u z.1)) (v z.2)
        (polaronR d U) (adjusted d D₀ U m) g ≤ b z) :
    trialMargin D₀ U p I J ≤
      box Z U m f I + chargeEdge U f I +
      (box Z U m f' J + chargeEdge U f' J) + ∫ z, b z ∂ν.prod ρ := by
  refine electronic_trial h hg hu hv hi hj hW hw D hs hb ?_
  exact hcap.mono fun z hz => (projected_surface (W z) (w z) (D z) (split (d := d) I (u z.1))
    (v z.2) hL (by linarith only [D₀.hu,h.applies.1] : 0 < U) hg hgauge (adjusted d D₀ U m)).trans hz

end FromZero.Patch
