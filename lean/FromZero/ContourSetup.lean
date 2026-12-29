-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PaySummation
public import ExactHubbard.ChargeGrid
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

def fullCells (t : G.Record) (Q : SetOfSites d L) := ((Q ∩ F G t).card : ℝ)
def sparseCells (t : G.Record) (Q : SetOfSites d L) := ((Q \ F G t).card : ℝ)
def boundedMass (U w : ℝ) (t : G.Record) (X : Occupation d L) (i : ℕ) (x : V d L) :=
  let Q := G.baseSet i x
  let f := fullCells G t Q
  let m := sparseCells G t Q
  let p := pay G U t X Q
  f*(1-w) ≤ Q.card * u G U X i x ∧
  Q.card * u G U X i x ≤ f*(2+w) + m/4 + p

end FromZero.Contours
