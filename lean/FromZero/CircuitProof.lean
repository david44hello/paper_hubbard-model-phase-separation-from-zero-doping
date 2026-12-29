-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.UniformPass
public import FromZero.ProductCost
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit
variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ}

lemma program_valid (hL : 4 ∣ L) (hu : 1 ≤ U)
    (p : GatePair d L) (hp : p ∈ program d hL U) :
    Allowed U p ∧ weight 1 p.1 ≤ runCap d / U := by
  have hpos := zero_lt_one.trans_le hu
  have hcap : 2/U * baseCap d ≤ runCap d / U := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (cap_bounds d).2.1 hpos.le
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨hv,hw,_⟩ := first_piece hL hpos h
    exact ⟨hv,((weight_mono (by norm_num : (1:ℝ) ≤ 2) _).trans hw).trans
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hcap)⟩
  · obtain ⟨hv,hw,_⟩ := second_piece hL hpos h
    have hh : shortLayerCap d / U ≤ baseCap d :=
      (div_le_self (shortLayerCap_pos d).le hu).trans (le_max_right _ _)
    exact ⟨hv,hw.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans hcap)⟩

theorem scheduled (d : Dim) : Scheduled d := by
  let C := max (runCap d) (totalCap d)
  have hc : runCap d ≤ C := le_max_left _ _
  refine ⟨C,(runCap_pos d).trans_le hc,3 * colorCount d,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*runCap d)] with U hu hs
  intro L inst hd
  have hpos := zero_lt_one.trans_le hu
  have hr : runCap d/U ≤ 1/2 := (div_le_iff₀ hpos).mpr (by linarith only [hs])
  let l := program d hd U
  let n := l.length - 1
  have hl : l.length = 3 * colorCount d := program_length hd U
  have hn : n+1 = l.length := by
    unfold n
    have h := colorCount_pos d
    omega
  refine ⟨fun j => (entry l j).1,fun j => (entry l j).2,n,by omega,
    schedule_of_list (fun p hp => (program_valid hd hu p hp).1) hn,?_,?_⟩
  · intro j hj
    exact (program_valid hd hu _ (entry_mem l (by omega : j < l.length))).2.trans
      (div_le_div_of_nonneg_right hc hpos.le)
  · rw [hn,evolve_all]
    unfold l C
    have hh : totalCap d / U^2 ≤ max (runCap d) (totalCap d) / U^2 :=
      div_le_div_of_nonneg_right (le_max_right (runCap d) (totalCap d)) (sq_nonneg U)
    exact le_trans (two_pass_estimate (d := d) hd hu hr) hh

end Circuit

/-- Lemma 2.1 for both dimensions. The symmetric first round recovers
the second-order term without same-grade commutator corrections. -/
theorem finite_circuit : lemma_2_1 :=
  fun d => Circuit.circuit_of_schedule (Circuit.scheduled d)

/-- This conditional energy deduction takes joint localization and leaf
estimates for the prescribed cutoffs. -/
theorem energy_of_estimates (hl : ∀ d, ProductGrid.LeafLaw d) :
    theorem_7_1 ∧ theorem_1_1 ∧ corollary_1_2 :=
  exact_grid_energy finite_circuit hl

end FromZero
