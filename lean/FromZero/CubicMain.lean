-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CubicFixed
public import FromZero.SelectedMain
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Selected
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- Exact linearity beginning at zero on the simple cubic lattice. -/
theorem cubic_line : DensityLaw .d3 :=
  linear_of_gain (gain_of_fixed (estimates cubic_fixed) (mass_law .d3) (charge_law .d3))

/-- The endpoint and both scaled limits in dimension three. -/
theorem cubic_endpoint : SharpLaw .d3 := sharp_of_density cubic_line

/-- The same translation works for both fractions and for the full state. -/
theorem cubic_cubes : CubeLaw .d3 :=
  cubes_of_origins (origins_of_aligned cubic_line
    (aligned_at_setup cubic_line (setup_available .d3)
      (cleaning_at (cleaning_law .d3) cubic_line _) (cost_at_setup (estimates cubic_fixed))))

theorem cubic_scaled : ScaledLaw .d3 ∧ DensityLaw .d3 :=
  ⟨scaled_of_physical cubic_line,cubic_line⟩

theorem main_of_planar (hp : ProjectedLaw .d2 (setupFor .d2)) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 := by
  apply main_of_selected
  intro d
  cases d
  · exact hp
  · exact cubic_fixed

end FromZero.Selected
