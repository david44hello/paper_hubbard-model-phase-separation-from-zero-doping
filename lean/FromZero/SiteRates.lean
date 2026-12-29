-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Phase
public import FromZero.AnchorSum
public import FromZero.SiteHits
public import FromZero.HitSum
public import FromZero.SeedHitSum
public import FromZero.StepUnhit
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

def additions (dist : A → A → ℝ) (r : ℕ) (X : Config A) :=
  Finset.univ.filter (addition dist r X)

def rate (W : Weights A) (κ : ℝ) (X : Config A) (I : Option (Rule A)) (x : A) :=
  phasePrice W κ X I (false,x) + phasePrice W κ X I (true,x)

def directHit (W : Weights A) (X : Config A) : Option (Rule A) → A → ℝ
  | none => firstHitSite W X
  | some R => fun x => hitSite W X x R

def extraRate (W : Weights A) (dist : A → A → ℝ) (r : ℕ)
    (X : Config A) (I : Option (Rule A)) (x : A) :=
  directHit W X I x + atAnchor (additions dist r X) (fun B => phaseHit W (X ∪ B) B I) x

def expense (W : Weights A) (X : Config A) (a : Rule A → ℝ) :=
  initialCost W X (discount W X a)

def rateCost (W : Weights A) (X : Config A) (a : Option (Rule A) → A → ℝ) (x : A) :=
  a none x + expense W X (fun R => a (some R) x)

def extraBudget (W : Weights A) (X : Config A) :=
  stopped W X + (∑ x, W.seed.base x) + count W X (fun x => W.seed.single x + W.seed.base x)

def baseBudget (W : Weights A) (κ : ℝ) (X : Config A) :=
  stopped W X + κ^2 * count W X W.seed.single

end FromZero.Match
