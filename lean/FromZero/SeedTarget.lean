-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SurfaceProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Record

/-- All operator and contour payments in the chain estimate have
been discharged. It remains to control the mark count of the seeds.
The error coefficient can be enlarged after the steepness is fixed. -/
theorem chain_of_seed (d : Dim) (D : Setup) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ lim : ℝ → ℝ,
    ∀ R ≥ R₀, seedInput d D R → ProductGrid.Chain d D (ChainRate.a d R) lim :=
  chain_from_geometry D (Contours.areaRate_pos d) (Contours.contour_surface d)

/-- The scalar seed estimate in the large-width regime. -/
def SeedGoal (d : Dim) (D : Setup) := ∀ᶠ R : ℝ in atTop, seedInput d D R

theorem chain_of_seed_goal {d : Dim} {D : Setup} (h : SeedGoal d D) :
    ∃ lim : ℝ → ℝ, ∀ᶠ R : ℝ in atTop, ProductGrid.Chain d D (ChainRate.a d R) lim := by
  obtain ⟨R₀,_,lim,hc⟩ := chain_of_seed d D
  refine ⟨lim,?_⟩
  unfold SeedGoal at h
  filter_upwards [eventually_ge_atTop R₀,h] with R hR hs
  exact hc R hR hs

end FromZero
