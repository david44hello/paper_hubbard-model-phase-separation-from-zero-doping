-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneProfile
public import WeakExchange.EmptyPrice
public import WeakExchange.CollarSum
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent.PlanarCost
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open WeakExchange.Absorb CellSurface
variable {R w : ℝ} {L n : ℕ} [NeZero L]
def interfaceCost (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window) (K : Cells .d2 L R w)
    (C₁ Cw C₂ b τ η : ℝ) (O : Region .d2 L) (f : Family (Fin n) L) :=
  let s := (q:ℝ)/R
  let X := surfaceCubes .d2 q O
  (C₁/w + C₁ * (12*b) + 1/w)*s*(X.card:ℝ) +
    C₁/s * (∑ i ∈ X, labelEmpty p l q K τ η f i) +
    Cw/s * (∑ i ∈ X, min (gamma p p₁ l l₁ q W K τ η C₂ f i) (s^2))

end ExactHubbard.Coherent.PlanarCost
