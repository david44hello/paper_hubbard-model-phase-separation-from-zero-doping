-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Physical
public import ExactHubbard.Maximal
public import FixedU.Slope
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- Exact linearity on a closed interval beginning at zero. -/
def Ray (e : ℝ → ℝ) (m r : ℝ) : Prop := ∀ x ∈ Set.Icc (0:ℝ) r, e x = m*x

def DensityLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ᶠ U : ℝ in atTop,
    HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      ∃ m : ℝ, Ray (hubEnergy d U) m ((1-ν) * critical d U)

/-- Scaled energy per volume in units of R, for holes of density ρ per scaled volume. -/
def scaled (d : Dim) (U ρ : ℝ) :=
  polaronR d U ^ 2 * polaronR d U ^ d.toNat *
    hubEnergy d U (ρ * polaronR d U ^ (-d.toReal))

def ScaledLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ᶠ U : ℝ in atTop,
    HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      ∃ m₀ : ℝ, Ray (scaled d U) m₀ ((1-ν) * rhoStarConst d)

/-- Include every possible slope when testing maximality. -/
def ends (d : Dim) (U : ℝ) :=
  {r ∈ Set.Icc (0:ℝ) 1 | ∃ m, Ray (hubEnergy d U) m r}

def SharpLaw (d : Dim) : Prop :=
  ∃ m δ : ℝ → ℝ,
    (∀ᶠ U in atTop, HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      0 < δ U ∧ IsGreatest (ends d U) (δ U) ∧ Ray (hubEnergy d U) (m U) (δ U)) ∧
    Tendsto (fun U => polaronR d U ^ 2 * m U) atTop (𝓝 (kappaConst d)) ∧
    Tendsto (fun U => polaronR d U ^ d.toNat * δ U) atTop (𝓝 (rhoStarConst d)) ∧
    (d = .d2 → Tendsto (fun U => Real.sqrt U * δ U) atTop (𝓝 (2 * rhoStarConst d)))

variable {d : Dim} {L : ℕ} [NeZero L]

def bad (ν ε a r : ℝ) := r < -ε * a ∨ r ∈ Set.Icc (ε*a) ((1-ν)*a)
def rich (ν a r : ℝ) := (1-ν)*a ≤ r

/-- Probability of a test on the signed number of missing electrons in one cube. -/
def test (ρ : Op d L) (P : ℝ → Prop) (q : ℕ) (x : V d L) :=
  ∑ X : Occupation d L, if P (missing (d := d) (cube q x) X) then basisProb ρ X else 0

def proportion (ρ : Op d L) (P : ℝ → Prop) (q : ℕ) (O : SetOfSites d L) (z : V d L) :=
  (∑ x ∈ O, test (d := d) ρ P q (x+z)) / O.card

def Both (ρ : Op d L) (ν ε ℓ U : ℝ) (q h : ℕ) (O : SetOfSites d L) : Prop :=
  let a := rhoStarConst d * ℓ ^ d.toNat
  ∃ z : V d L,
    proportion (d := d) ρ (bad ν ε a) q O z ≤ ε ∧
    h / (3 * critical d U * (torusSites d L : ℝ)) - ε ≤
      proportion (d := d) ρ (rich ν a) q O z

/-- The threshold for repulsion precedes the tolerance. The threshold for scale
is uniform in U. Every division by disjoint cubes is allowed, including regular grids. -/
def CubeLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ U₀ : ℝ, 0 < U₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ U ≥ U₀, ∀ t ≥ t₀, ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧
      ℓ * polaronR d U = q ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L →
        ∀ h ≤ torusSites d L, holeDensity d L h ≤ (1-ν) * critical d U →
        ∀ ρ : Op d L, IsHubbardGround d L U h ρ →
        ∀ O : SetOfSites d L, Division (d := d) ε q O → Both (d := d) ρ ν ε ℓ U q h O

end FromZero
