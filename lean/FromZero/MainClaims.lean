-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Model
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- Theorem 1.1. Linearity at all densities from zero to the stated cutoff. -/
def theorem_1_1 : Prop := ∀ d : Dim, DensityLaw d

/-- Corollary 1.2. The positive maximal endpoint, both limits and the planar scaling. -/
def corollary_1_2 : Prop := ∀ d : Dim, SharpLaw d

/-- Theorem 1.3. Both expected fractions on the same translated grid at every large scale. -/
def theorem_1_3 : Prop := ∀ d : Dim, CubeLaw d

/-- Theorem 7.1. The printed formula together with its scaled form used in Section 7. -/
def theorem_7_1 : Prop := ∀ d : Dim, ScaledLaw d ∧ DensityLaw d

end FromZero
