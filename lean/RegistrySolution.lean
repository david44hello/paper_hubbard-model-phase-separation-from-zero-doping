-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Charge
public import FromZero.Empty
public import FromZero.Spatial
public import FromZero.Witness
public import FromZero.Steps
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- The estimate on one fixed set of circuit parameters suffices, with the
two cost estimates using the very same error function. -/
theorem energy_at_fixed_setup (h : ∀ d, FixedConstruction d) :
    theorem_7_1 ∧ theorem_1_1 ∧ corollary_1_2 := by
  have he := main_of_gain fun d => gain_of_fixed (h d) (mass_law d) (charge_law d)
  exact ⟨printed_and_scaled he,he,corollary_from_line he⟩

/-- This conditional reduction takes three groups of explicit inputs.
The proofs in FromZero.MainProof require no such hypotheses.
The leaf estimate includes the chain estimate at the same rates. -/
theorem conditional_main (hc : lemma_2_1) (hl : proposition_6_1)
    (hs : ∀ d, OriginLaw d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 := by
  obtain ⟨hz,he,ha⟩ := energy_from_labels hc hl mass_law
  exact ⟨he,ha,spatial_conclusion hs,hz⟩

theorem energy_results (hc : lemma_2_1) (hl : proposition_6_1) :
    theorem_7_1 ∧ theorem_1_1 ∧ corollary_1_2 :=
  energy_from_labels hc hl mass_law

theorem expected_costs (hl : proposition_6_1) : corollary_7_2 := corollary_of_leaf hl

end FromZero
