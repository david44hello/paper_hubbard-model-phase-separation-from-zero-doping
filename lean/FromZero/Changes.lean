-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Matching
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable (W : Weights A)

/-- A move swaps positions in one species only. -/
def move (u : Defect A) (z : A) (v : Defect A) : Defect A :=
  (v.1, if v.1 = u.1 then Equiv.swap u.2 z v.2 else v.2)

def movePairs (u : Defect A) (z : A) (π : Pairs A) : Pairs A :=
  π.image fun p => ((move u z (false,p.1)).2, (move u z (true,p.2)).2)

def nearMove (dist : A → A → ℝ) (r : ℕ) (X : Config A) (u : Defect A) (z : A) :=
  u ∈ X ∧ (u.1,z) ∉ X ∧ dist u.2 z ≤ r

def addition (dist : A → A → ℝ) (r : ℕ) (X B : Config A) :=
  Disjoint X B ∧ (holes B).Nonempty ∧ (holes B).card = (doubles B).card ∧
    (holes B).card ≤ r ∧ ∀ u ∈ B, ∀ v ∈ B, dist u.2 v.2 ≤ r

def hits (π : Pairs A) (u : Defect A) (B : Config A) :=
  ∃ v ∈ B, incident π u v

def penalty (u : Defect A) (a : A) (X : Config A) (π : Pairs A) :=
  (if u.1 = false ∧ u.2 ∈ marks X π then W.w u.2 a else 0) +
    ∑ p ∈ π, if u = (false,p.1) ∨ u = (true,p.2) then W.w a p.2 + W.w p.1 a else 0

def Comparable (C x y : ℝ) := x ≤ C*y ∧ y ≤ C*x

def LocalBound (dist : A → A → ℝ) (r : ℕ) (C : ℝ) (X : Config A) : Prop :=
  (∀ u z, nearMove dist r X u z →
    let Y := X.image (move u z)
    ∀ t, Comparable C (partition W X t) (partition W Y t) ∧
    ∀ π ∈ matchings X, Comparable C (weight W X t π) (weight W Y t (movePairs u z π))) ∧
  ∀ B, addition dist r X B →
    let Y := X ∪ B
    (∃ F : Pairs A → Pairs A, (matchings Y).image F = matchings X ∧
      (∀ τ ∈ matchings Y, ∀ p ∈ τ, (false,p.1) ∉ B → (true,p.2) ∉ B → p ∈ F τ) ∧
      ∀ t, ∀ π ∈ matchings X,
        (∑ τ ∈ matchings Y, if F τ = π then weight W Y t τ else 0) ≤ C*weight W X t π ∧
        ∀ u ∈ X, ∀ a ∈ holes B,
          (∑ τ ∈ matchings Y, if F τ = π ∧ hits τ u B then weight W Y t τ else 0) ≤
            C*penalty W u a X π * weight W X t π) ∧
    ∀ t, Comparable C (partition W X t) (partition W Y t) ∧
      ∀ β ∈ matchings B,
        let p := mean W Y t (fun τ => ind (β ⊆ τ))
        1/C ≤ p ∧ ∀ f : Pairs A → ℝ,
          mean W Y t (fun τ => ind (β ⊆ τ) * f (τ \ β)) = p * mean W X t f

def touch (u : Defect A) (T : Config A) (π τ : Pairs A) :=
  u ∈ T ∧ (hits π u T ∨ hits τ u T)

def twoStep (X : Config A) (r : Rule A)
    (f : Pairs A → Pairs A → Pairs A → Pairs A → Config A → ℝ) :=
  stepMean W X r fun π τ T =>
    (stepMean W X (r.next T true) (f π τ) + stepMean W X (r.next T false) (f π τ)) / 2

def active (X : Config A) (r : Rule A) (u : Defect A) :=
  twoStep W X r fun π τ π' τ' T => ind (touch u T π τ ∨ touch u T π' τ')

def started (X : Config A) (f : Pairs A → Pairs A → Config A → ℝ) :=
  startMean W X fun π S => mean W X false fun τ =>
    f π τ (grow S ∅ (π.filter fun p => (true,p.2) ∉ S) τ)

def penaltyStart (X : Config A) (κ : ℝ) (u : Defect A) :=
  started W X (fun π τ T => ind (touch u T π τ)) +
    if u.1 then 0 else κ^2 * W.seed.single u.2 * markProb W X u.2

def stepProb (X : Config A) (r : Rule A) (T : Config A) :=
  stepMean W X r fun _ _ U => ind (U = T)
def startProb (X : Config A) (T : Config A) := startMean W X fun _ U => ind (U = T)

def loss (X : Config A) (f : Config A → Config A) (p p' : Config A → ℝ) :=
  1 - ∑ T ∈ X.powerset, Real.sqrt (p T * p' (f T))

def moveRule (r : Rule A) (u : Defect A) (z : A) : Rule A :=
  ⟨r.S.image (move u z), r.prior.image (move u z), r.a, r.b⟩

def StepBound (dist : A → A → ℝ) (r : ℕ) (κ C : ℝ) (X : Config A) : Prop :=
  (∀ u z, nearMove dist r X u z →
    let Y := X.image (move u z)
    let f := fun T : Config A => T.image (move u z)
    let v := (u.1,z)
    loss X f (startProb W X) (startProb W Y) ≤
      C * min (penaltyStart W X κ u) (penaltyStart W Y κ v) ∧
    ∀ R : Rule A, R.valid X →
      let R' := moveRule R u z
      loss X f (stepProb W X R) (stepProb W Y R') ≤
        C * min (active W X R u) (active W Y R' v)) ∧
  ∀ B, addition dist r X B →
    let Y := X ∪ B
    loss X id (startProb W X) (startProb W Y) ≤
      C * started W Y (fun _ _ T => ind (¬Disjoint T B)) ∧
    ∀ R : Rule A, R.valid X →
      loss X id (stepProb W X R) (stepProb W Y R) ≤
        C * twoStep W Y R (fun _ _ _ _ T => ind (¬Disjoint T B))

def InsertBound (dist : A → A → ℝ) (r : ℕ) (C : ℝ) (X : Config A) : Prop :=
  let Bs := Finset.univ.filter (addition dist r X)
  (∀ R : Rule A, R.valid X →
    (∑ B ∈ Bs, stepMean W (X ∪ B) R (fun _ _ T => ind (¬Disjoint T B))) ≤
      C * stepMean W X R (fun _ _ T => T.card)) ∧
  (∑ B ∈ Bs, startMean W (X ∪ B) (fun _ T => ind (¬Disjoint T B))) ≤
    C * (∑ x, W.seed.base x) + C * startMean W X (fun _ T => (doubles T).card) +
      C * count W X (fun x => W.seed.single x + W.seed.base x)

/-- Uniformity in the torus, the seeds and their local modulus. -/
def Uniform (d : Dim) (P : ∀ L : ℕ, [NeZero L] → Weights (V d L) →
    ℕ → ℝ → ℝ → Config (V d L) → Prop) : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ C₁ : ℝ, 0 < C₁ → ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
    s.good d.toNat r (distance (d := d)) C₁ κ →
      ∀ X : Config (V d L), allowed X → P L (law (d := d) s) r κ C X

def LocalLaw (d : Dim) := Uniform d fun _ _ W r _ C => LocalBound W (distance (d := d)) r C
def StepLaw (d : Dim) := Uniform d fun _ _ W r κ C => StepBound W (distance (d := d)) r κ C
def InsertLaw (d : Dim) := Uniform d fun _ _ W r _ C => InsertBound W (distance (d := d)) r C

end FromZero.Match
