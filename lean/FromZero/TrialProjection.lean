-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectedTrial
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
    {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ι → Vec d L}

theorem projected_trial (h : TrialData D₀ Z U m p)
    (hg : Gap (d := d) I J)
    (h₁ : Observes ν I f F) (h₂ : Observes ν J f' F)
    (hd : ∀ z i, ∀ x ∉ I ∪ J, doubleOp x (F z i) = 0)
    {b : Ω → ℝ} (hb : Integrable b ν)
    (hcap : ∀ᵐ z ∂ν, projectedCost I J U (adjusted d D₀ U m) (F z) ≤ b z) :
    trialMargin D₀ U p I J ≤
      box Z U m f I + chargeEdge U f I +
      (box Z U m f' J + chargeEdge U f' J) + ∫ z, b z ∂ν := by
  obtain ⟨hi,he⟩ := edge_mean h₁ h₂
  let K := 272 * (d.toNat:ℝ) * polaronR d U ^ 2
  have hx := measured_trial h hg h₁ h₂ hd (hb.add (hi.const_mul K))
    (hcap.mono (fun z hz => (projection_sum (by linarith only [D₀.hu,h.applies.1] : 4 ≤ U)
      ((by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) h.applies.2.1))
      hg.disjoint (F z) (hd z) (exchangeDensity d.toNat) (adjusted d D₀ U m)).trans
        (add_le_add_left hz _)))
  simp only [Pi.add_apply] at hx
  rw [integral_add hb (hi.const_mul K),integral_const_mul,he] at hx
  unfold K at hx
  unfold chargeEdge
  linarith only [hx]

end FromZero.Patch
