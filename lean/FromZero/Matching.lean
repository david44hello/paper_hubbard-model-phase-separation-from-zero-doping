-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Model
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- False denotes a hole and true a doubly occupied site. The two defects
remain distinct even if they occur at the same place. -/
abbrev Defect (A : Type) := Bool × A
abbrev Config (A : Type) := Finset (Defect A)
abbrev Pairs (A : Type) := Finset (A × A)

variable {A : Type} [Fintype A] [DecidableEq A]

def holes (X : Config A) : Finset A := Finset.univ.filter fun x => (false,x) ∈ X
def doubles (X : Config A) : Finset A := Finset.univ.filter fun x => (true,x) ∈ X
def allowed (X : Config A) := (doubles X).card ≤ (holes X).card

/-- The first coordinate is the hole. Reading the second coordinate as the
input, this is exactly the graph of an injection from doublons to holes. -/
def Valid (X : Config A) (π : Pairs A) : Prop :=
  π.image Prod.snd = doubles X ∧ π.image Prod.fst ⊆ holes X ∧
  Set.InjOn Prod.snd {p : A × A | p ∈ π} ∧ Set.InjOn Prod.fst {p : A × A | p ∈ π}

def marks (X : Config A) (π : Pairs A) := holes X \ π.image Prod.fst
def incident (π : Pairs A) (u v : Defect A) : Prop :=
  (u.1 = false ∧ v.1 = true ∧ (u.2,v.2) ∈ π) ∨
  (v.1 = false ∧ u.1 = true ∧ (v.2,u.2) ∈ π)

def linked (π τ : Pairs A) (u v : Defect A) :=
  incident π u v ∨ incident τ u v

def component (π τ : Pairs A) (u : Defect A) : Config A :=
  Finset.univ.filter fun v => Relation.ReflTransGen (linked π τ) u v

def openPaths (X : Config A) (π τ : Pairs A) :=
  (marks X π).image fun x => component π τ (false,x)

def grow (S V₀ : Config A) (π τ : Pairs A) :=
  S ∪ (S \ V₀).biUnion (component π τ)

structure Rule (A : Type) where
  S : Config A
  prior : Config A
  a : Bool
  b : Bool

def Rule.valid (X : Config A) (r : Rule A) :=
  r.prior ⊆ r.S ∧ r.S ⊆ X ∧ allowed (X \ r.S) ∧ allowed (X \ r.prior)

def Rule.next (r : Rule A) (T : Config A) (i : Bool) : Rule A :=
  if i then ⟨T, r.prior, r.b, r.b⟩ else ⟨T, r.S, r.a, r.a⟩

def Step (X S T : Config A) : Prop :=
  ∃ r : Rule A, r.valid X ∧ r.S = S ∧
    ∃ π τ, Valid (X \ S) π ∧ Valid (X \ r.prior) τ ∧ T = grow S r.prior π τ

/-- Both deterministic assertions hold along every sequence of possible steps.
The geometric weights are those of the stopping rule before normalization. -/
def HolesBound (A : Type) [Fintype A] [DecidableEq A] : Prop :=
  ∀ X : Config A, allowed X → ∀ S : ℕ → Config A, S 0 ⊆ X →
  (∀ j, Step X (S j) (S (j+1))) →
  (∀ j, (holes (S j)).card ≤ (holes (S 0)).card +
    2 * ∑ i ∈ Finset.range j, (doubles (S (i+1))).card) ∧
  (∑' j : ℕ, (1/2:ℝ)^j * (S j).card) ≤
    2 * (S 0).card + 5 * ∑' j : ℕ, (1/2:ℝ)^j * (doubles (S j)).card

structure Seeds (A : Type) where
  single : A → ℝ
  pair : A → A → ℝ

def Seeds.base (s : Seeds A) (x : A) := s.pair x x

def Seeds.bounded (s : Seeds A) :=
  (∀ x, s.single x ∈ Set.Icc (0:ℝ) (1/2)) ∧
  ∀ x y, s.pair x y ∈ Set.Icc (0:ℝ) (1/2)

def Seeds.good (s : Seeds A) (n r : ℕ) (dist : A → A → ℝ) (C κ : ℝ) : Prop :=
  s.bounded ∧ κ ∈ Set.Icc (0:ℝ) 1 ∧
  (∀ x y, dist x y ≤ r → |s.single x - s.single y| ≤ κ * s.single x) ∧
  (∀ x y, s.single y ≤ C * (1+dist x y)^(2*n+2) * s.single x) ∧
  (∀ x y u v, s.pair u v ≤ C * (1+dist x u)^(2*n+2) * (1+dist y v)^(2*n+2) * s.pair x y) ∧
  (∀ x y, s.base x + s.base y ≤ C * s.pair x y) ∧
  ∀ x y, s.base y ≤ C * (1+dist x y)^(2*n+2) * s.base x

def kernel (n : ℕ) (dist : A → A → ℝ) (x y : A) := ((1+dist x y)^(3*n+3))⁻¹

structure Weights (A : Type) where
  w : A → A → ℝ
  seed : Seeds A

variable (W : Weights A)

def weight (X : Config A) (t : Bool) (π : Pairs A) :=
  (∏ p ∈ π, W.w p.1 p.2 * (if t then 1-W.seed.pair p.1 p.2 else 1)) *
  ∏ x ∈ marks X π, if t then 1-W.seed.single x else 1

def matchings (X : Config A) := Finset.univ.filter (Valid X)
def partition (X : Config A) (t : Bool) := ∑ π ∈ matchings X, weight W X t π
def mean (X : Config A) (t : Bool) (f : Pairs A → ℝ) :=
  (∑ π ∈ matchings X, weight W X t π * f π) / partition W X t

def ind (P : Prop) : ℝ := if P then 1 else 0
def markProb (X : Config A) (x : A) := mean W X false fun π => ind (x ∈ marks X π)
def count (X : Config A) (g : A → ℝ) := ∑ x, g x * markProb W X x

def two (X : Config A) (f : Pairs A → Pairs A → ℝ) :=
  mean W X false fun π => mean W X false (f π)

def pathCost (X : Config A) (g : A → ℝ) :=
  two W X fun π τ => ∑ x ∈ marks X π, g x * (doubles (component π τ (false,x))).card

def stepMean (X : Config A) (r : Rule A) (f : Pairs A → Pairs A → Config A → ℝ) :=
  mean W (X \ r.S) r.a fun π => mean W (X \ r.prior) r.b fun τ =>
    f π τ (grow r.S r.prior π τ)

/-- Given a matching, choose independently a subset of its pairs and a subset of its marks. -/
def bernoulli {ι : Type} [DecidableEq ι] (f : ι → ℝ) (D B : Finset ι) :=
  ∏ x ∈ D, if x ∈ B then f x else 1-f x

def seedSet (P : Pairs A) (H : Finset A) : Config A :=
  ((H ∪ P.image Prod.fst).image fun x => (false,x)) ∪
  ((P.image Prod.snd).image fun x => (true,x))

def startMean (X : Config A) (f : Pairs A → Config A → ℝ) :=
  mean W X false fun π =>
    ∑ P ∈ π.powerset, ∑ H ∈ (marks X π).powerset,
       bernoulli (fun p => W.seed.pair p.1 p.2) π P *
       bernoulli W.seed.single (marks X π) H * f π (seedSet P H)

def firstRule (S : Config A) : Rule A := ⟨S, ∅, true, false⟩

def future (X : Config A) (f : Config A → ℝ) : ℕ → Rule A → ℝ
  | 0, r => f r.S
  | j+1, r => stepMean W X r fun _ _ T =>
      (future X f j (r.next T true) + future X f j (r.next T false)) / 2

def stopped (X : Config A) :=
  ∑' j : ℕ, (1/2:ℝ)^(j+1) * startMean W X fun _ S =>
    future W X (fun T => ((doubles T).card : ℝ)) j (firstRule S)

def distance {d : Dim} {L : ℕ} [NeZero L] (x y : V d L) := HubbardFerro.torusDist (x-y)

def law {d : Dim} {L : ℕ} [NeZero L] (s : Seeds (V d L)) : Weights (V d L) :=
  ⟨kernel d.toNat (distance (d := d)), s⟩

end FromZero.Match
