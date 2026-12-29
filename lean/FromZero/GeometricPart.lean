-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MotionCost
public import FromZero.Prescribed
public import FromZero.ReadAngle
public import ExactHubbard.RampChange
public import ExactHubbard.AngleRate
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}

def gradFee (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L)
    (p : V d L → ℝ) (y : V d L) :=
  let t := 8*(r:ℝ) / G.q
  (8*4^r : ℝ)*t^2 * (G.χsq j x y * p y) +
    8*(r:ℝ)*t^4 * Match.ind (y ∈ faceLayer d L G.q (G.sideAt j) x)

def gradOsc (G : Layout d L) (j : ℕ) (x : V d L) (Q : SetOfSites d L) :=
  sSup {v | ∃ y ∈ Q, ∃ z ∈ Q, v = |G.χsq j x y - G.χsq j x z|}

end FromZero.Record
