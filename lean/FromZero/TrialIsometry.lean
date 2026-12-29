-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.JoiningTrial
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

open MeasureTheory Join Leaf Restore
variable {d : Dim} {L : ℕ} [NeZero L] {U m p : ℝ} {Z : Potential d L} {D₀ : Setup}
    {I J : SetOfSites d L} {f f' : Ensemble d L}
    {α β γ δ ζ ι κ Ω Ψ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype ζ] [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {ν : Measure Ω} {ρ : Measure Ψ} [SFinite ν] [SFinite ρ]
    {g g' : Occupation d L → ℝ}
    {u : Ω → ι → Occupation d L → Fock α} {v : Ψ → κ → Occupation d L → Fock β}
    {W : Ω × Ψ → Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Ω × Ψ → Fock γ}

/-- Each exterior label may have its own isometry and spin texture.
The bound on the interposed layer is the only energy input beyond
the physical constraints and the minimum on the entire torus. -/
theorem joint_trial (h : TrialData D₀ Z U m p)
    (hg : Gap (d := d) I J)
    (hu : Represents ν I f u) (hv : Represents ρ J f' v)
    (h₁ : Order I g) (h₂ : Order (I ∪ J) g')
    (hW : ∀ z, (W z)ᴴ * W z = 1) (hw : ∀ z, ‖w z‖ = 1)
    (D : Ω × Ψ → LayerMap (I ∪ J) δ ζ)
    {b : Ω × Ψ → ℝ} (hb : Integrable b (ν.prod ρ))
    (hcap : ∀ᵐ z ∂ν.prod ρ, tested (d := d) (layerTest (d := d) U (exchangeDensity d.toNat)
      (adjusted d D₀ U m) (I ∪ J)ᶜ)
      (assemble I J g g' (W z) (w z) (D z) (u z.1) (v z.2)) ≤ b z) :
    trialMargin D₀ U p I J ≤ box Z U m f I + box Z U m f' J +
      ∫ z, b z ∂ν.prod ρ := by
  obtain ⟨hF,hF',_⟩ := measured_marginals hu hv h₁ h₂ hg.disjoint hW hw D
  refine measured_trial h hg hF hF' ?_ hb hcap
  intro z i x hx
  exact (D z).double_zero _ _ _ _ hx

end FromZero.Patch
