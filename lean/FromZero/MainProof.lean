-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneFixed
public import FromZero.CubicMain
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- All three main claims, together with the scaled and physical formulations in Section 7. -/
theorem main_results : theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 :=
  Selected.main_of_planar Layout.planar_fixed

theorem linearity : theorem_1_1 := main_results.1

theorem endpoints : corollary_1_2 := main_results.2.1

theorem spatial_fractions : theorem_1_3 := main_results.2.2.1

theorem scaled_linearity : theorem_7_1 := main_results.2.2.2

end FromZero
