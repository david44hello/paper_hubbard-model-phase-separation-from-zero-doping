-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Changes
public import FromZero.Circuit
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match
variable {d : Dim} {L : ℕ} [NeZero L]

def defects (X : Occupation d L) : Config (V d L) :=
  ((emptySites X).image fun x => (false,x)) ∪
    ((doublons (d := d) X).image fun x => (true,x))

def tilted (Z : Potential d L) (U μ : ℝ) : Op d L :=
  Z.ham U + ((2*d.toReal - μ / polaronR d U ^ 2 : ℝ) : ℂ) •
    chargeOp (d := d) Finset.univ

def cleaning (Z : Potential d L) (U μ ε κ C : ℝ) (s : Seeds (V d L)) (ψ : Vec d L) :=
  let G := tilted Z U μ
  let W := law (d := d) s
  let J := exchangeJ U
  U/2 * (∑ X, ‖ψ X‖^2 * stopped W (defects (d := d) X)) -
    C*ε*J * (∑ x, s.base x) * ‖ψ‖^2 -
    C * (∑ X, ‖ψ X‖^2 * count W (defects (d := d) X)
      (fun x => (κ^2+ε*J)*s.single x + ε*J*s.base x)) ≤
    expect G ψ - groundEnergy G ⊤ * ‖ψ‖^2

def CleaningLaw (d : Dim) : Prop :=
  ∀ s₀ : ℕ, 3 ≤ s₀ → ∀ C₀ C₁ : ℝ, 0 < C₀ → 0 < C₁ →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L → ∀ ε ∈ Set.Icc (0:ℝ) 1,
    ∀ Z : Potential d L, Z.good U C₀ ε s₀ → ∀ μ ∈ Set.Icc (0:ℝ) C₁,
    ∀ s : Seeds (V d L), ∀ κ, s.good d.toNat s₀ (distance (d := d)) C₁ κ →
      ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, cleaning Z U μ ε κ C s ψ

namespace Match
variable {A : Type} [Fintype A] [DecidableEq A]

def OpenComponents (X : Config A) (π τ : Pairs A) : Prop :=
  (openPaths X π τ).card + (doubles X).card = (holes X).card ∧
  ∀ u ∈ X, let B := component π τ u
    (B ∈ openPaths X π τ ↔ (holes B).card = (doubles B).card + 1) ∧
    (B ∈ openPaths X π τ → ∃ x y, marks X π ∩ holes B = {x} ∧
      marks X τ ∩ holes B = {y} ∧ (B.card = 1 ↔ x = y))

def GainBound (W : Weights A) (c : ℝ) (X : Config A) : Prop :=
  (∀ π ∈ matchings X, ∀ τ ∈ matchings X, OpenComponents X π τ) ∧
  c * mean W X false (fun π => ∑ p ∈ π, W.seed.pair p.1 p.2) +
    c * pathCost W X W.seed.single ≤ stopped W X ∧
  ∀ x, markProb W X x ≤ 1/2 →
    markProb W X x ≤ 2 * two W X (fun π τ =>
      ind (x ∈ marks X π ∧ (doubles (component π τ (false,x))).Nonempty))

def GainLaw (d : Dim) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), s.bounded →
    ∀ X : Config (V d L), allowed X → GainBound (law (d := d) s) c X

def variation (W : Weights A) (X B : Config A) (g : A → ℝ) :=
  two W X fun π τ => ∑ x ∈ marks X π,
    let D := component π τ (false,x)
    if Disjoint D B then 0 else (g x - ∑ y ∈ marks X τ ∩ holes D, g y)^2

def CountBound (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (C : ℝ) (X : Config A) : Prop :=
  ∀ g : A → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
    (∀ u z, nearMove dist r X u z →
      (count W (X.image (move u z)) g - count W X g)^2 ≤
        (if u.1 then 0 else C*(g z - g u.2)^2 * markProb W X u.2 ^ 2) +
        C * variation W X {u} g) ∧
    ∀ B, addition dist r X B →
      (count W (X ∪ B) g - count W X g)^2 ≤ C * variation W (X ∪ B) B g

def bare {d : Dim} {L : ℕ} [NeZero L] : Weights (V d L) :=
  law (d := d) (L := L) ⟨fun _ => 0, fun _ _ => 0⟩

def CountLaw (d : Dim) : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ [NeZero L],
  ∀ X : Config (V d L), allowed X →
    CountBound (bare (d := d)) (distance (d := d)) r C X

end Match

end FromZero
