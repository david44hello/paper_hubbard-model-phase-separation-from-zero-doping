-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Lattice and Fock definitions adapted under the Apache License 2.0.
module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-! ## The model -/

section ModelPart

/-- Spatial dimension of the hypercubic lattice `Λ = (ℤ / Lℤ)^d`: `d = 2` (square) or `d = 3` (simple cubic). -/
inductive Dim where
  | d2
  | d3
  deriving DecidableEq, Repr

/-- Natural-number dimension `2` or `3`. -/
def Dim.toNat : Dim → ℕ
  | .d2 => 2
  | .d3 => 3

/-- Real-number dimension `2` or `3`. -/
def Dim.toReal : Dim → ℝ
  | .d2 => 2
  | .d3 => 3

/-- Admissible even torus side length `L ≥ 4`. -/
def IsEvenTorusSize (L : ℕ) : Prop :=
  4 ≤ L ∧ Even L

/-- Number of lattice sites `N = L^d` on the torus `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1`. -/
def torusSites (d : Dim) (L : ℕ) : ℕ :=
  L ^ d.toNat

/-- Effective antiferromagnetic exchange coupling `J = 4 / U` in unit-hopping convention `t = 1`, for `U > 0`. -/
def exchangeJ (U : ℝ) : ℝ :=
  4 / U

/-- The length scale `R = J^{-1 / (d + 2)} = (4 / U)^{-1 / (d + 2)}`, for `U > 0`. -/
def polaronR (d : Dim) (U : ℝ) : ℝ :=
  (exchangeJ U) ^ (-(1 : ℝ) / (d.toReal + 2))

/-- Hole density `δ = h / N` on `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1` and `h ≤ N`. -/
def holeDensity (d : Dim) (L h : ℕ) : ℝ :=
  (h : ℝ) / (torusSites d L : ℝ)

/-- Hubbard excess energy `X_h = E_h - E_0 - h (U / 2 - 2 d)`. -/
def excessX (d : Dim) (E_h E_0 U : ℝ) (h : ℕ) : ℝ :=
  E_h - E_0 - (h : ℝ) * (U / 2 - 2 * d.toReal)

end ModelPart

/-! ## Fermionic Fock space and the Hubbard Hamiltonian -/

section FockPart

open scoped BigOperators InnerProductSpace

section Fermions
attribute [local instance high] FiniteDimensional.finiteDimensional_self

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fermionic Fock space over the orbitals `ι`, in the occupation-number basis: the basis vector
of `S : Finset ι` has exactly the orbitals in `S` occupied. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Exchange sign of two orbitals in a fixed enumeration of `ι`. -/
def orbSign (k i : ι) : ℝ :=
  if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{number of occupied orbitals of S before i}`. -/
def jwSign (i : ι) (S : Finset ι) : ℝ := ∏ k ∈ S, orbSign k i

/-- Annihilation operator `c_i`. -/
def annihilate (i : ι) : Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S)
  map_add' ψ χ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' z ψ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Creation operator `c_i†`, the adjoint of `c_i`. -/
def create (i : ι) : Module.End ℂ (Fock ι) := LinearMap.adjoint (annihilate i)

/-- Vectors with exactly `n` electrons. -/
def electronSector (ι : Type*) [Fintype ι] (n : ℕ) : Submodule ℂ (Fock ι) where
  carrier := {ψ | ∀ S : Finset ι, S.card ≠ n → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The infimum of the real part of `⟨ψ, A ψ⟩` over unit vectors of `K`. For a self-adjoint `A`, like the
Hamiltonians below, `⟨ψ, A ψ⟩` is real, and this is the ground energy of `A` on the subspace `K`. By the
convention for `sInf ∅` the value is `0` when `K` is the zero space, which does not occur
in the theorems. -/
def groundEnergy (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}

end Fermions

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- Nearest-neighbour hopping with unit amplitude,
`V_hop = -∑_{⟨xy⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})`, written as a sum over ordered pairs. -/
def hoppingOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  -∑ x : V, ∑ y : V, if G.Adj x y then
      ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Centered Hubbard Hamiltonian `H = V_hop + (U/2) ∑_x (n_x - 1)^2`, repulsive for `U > 0`. -/
def hubbardOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + ((U / 2 : ℝ) : ℂ) • ∑ x : V, (siteNumber x - 1) ^ 2

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S^a_x = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. It vanishes on empty and on
doubly occupied sites. -/
def spinOp (a : Fin 3) (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Projection onto single occupation of `x`, as the polynomial `n_x (2 - n_x)`. -/
def singleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) := siteNumber x * (2 - siteNumber x)

/-- Singlet projection `P_{xy}` of two distinct sites: zero unless both are singly occupied, and
`1/4 - S_x · S_y` there. -/
def singletOp (x y : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (singleOp x * singleOp y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- An occupation set without doubly occupied sites. -/
def NoDouble (S : Finset (V × Fin 2)) : Prop := ∀ x : V, ¬((x, 0) ∈ S ∧ (x, 1) ∈ S)

instance : DecidablePred (NoDouble (V := V)) := fun S => by unfold NoDouble; infer_instance

/-- The projected space without double occupation. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ S : Finset (V × Fin 2), ¬NoDouble S → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- Hubbard ground energy with `n` electrons on the finite graph `G`, for `n ≤ 2 |V|`. -/
def hubbardEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (hubbardOp G U) (electronSector (V × Fin 2) n)

end Lattice

section Torus

/-- Sites of the periodic lattice `(ℤ / Lℤ)^d`, for `L ≥ 1`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbour graph of `(ℤ / Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d L : ℕ) : DecidableRel (torusGraph d L).Adj := fun x y => by
  unfold torusGraph; infer_instance

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_h` at `N - h` electrons on `(ℤ / Lℤ)^d`, for `h ≤ N`. (For `h > N` the
truncated subtraction gives zero electrons.) -/
def torusE (h : ℕ) : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L - h)

/-- `X_h = E_h - E_0 - h (U/2 - 2d)`. -/
def torusX (h : ℕ) : ℝ := excessX d (torusE d L U h) (torusE d L U 0) U h

end Torus

end FockPart

/-! ## The exchange density -/

section ExchangePart

open scoped BigOperators

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the singlet projections over the unoriented bonds of `G`. -/
def exchangeOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- `A(G)`: the maximum of the exchange sum over unit vectors with one electron on every site, written
as minus the ground energy of its negative. -/
def undopedMax (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -groundEnergy (-exchangeOp G)
    (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V))

end Exchange

/-- The exchange density on even tori. The library proves that this limit superior is a positive limit for both dimensions. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d)
    Filter.atTop

end ExchangePart

/-! ## Ground states -/

section StatesPart

open scoped BigOperators InnerProductSpace

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `tr (A ρ)` of a self-adjoint operator in the state with density operator `ρ`. -/
def stateExpect (A ρ : Module.End ℂ (Fock ι)) : ℝ := (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- Ground states of a self-adjoint operator `A` on `K`, pure or mixed: positive operators `ρ` of trace one that are carried by
`K` and have the lowest expectation of `A`. -/
def IsGroundState (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K

end Vectors

end StatesPart
end HubbardCoexistence
namespace HubbardFerro
open Filter Topology MeasureTheory HubbardCoexistence
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-! ## The uncentered Hubbard model -/

section Models

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-occupancy projection `n_{x↑} n_{x↓}` at site `x`. -/
def doubleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
    (create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- The Hubbard Hamiltonian `H = -∑_{⟨x,y⟩,σ} (c*_{xσ} c_{yσ} + c*_{yσ} c_{xσ}) + U ∑_x n_{x↑} n_{x↓}`
in the paper. On a fixed electron-number sector it differs from the centered Hamiltonian
`HubbardCoexistence.hubbardOp` by an additive constant, so both have the exact same ground states. -/
def hubbardModelOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + (U : ℂ) • ∑ x : V, doubleOp x

/-- Ground states, pure or mixed, of the Hubbard Hamiltonian `H` on `(ℤ / Lℤ)^d` with `N - h` electrons. -/
def IsHubbardGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (hubbardModelOp (torusGraph d.toNat L) U)
    (electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ
end Models

/-! ## Continuum Fermi constants -/

section Constants

/-- Volume `τ_d` of the unit ball in `ℝ^d`: `τ_2 = π`, `τ_3 = 4π / 3`. -/
def unitBallVol : Dim → ℝ
  | .d2 => Real.pi
  | .d3 => 4 * Real.pi / 3

/-- The semiclassical constant `L_{1,d} = (1 / (1 + d/2)) * τ_d / (2π)^d`. -/
def fermiL1 (d : Dim) : ℝ :=
  (1 + d.toReal / 2)⁻¹ * (unitBallVol d / (2 * Real.pi) ^ d.toNat)

/-- Density `ϱ(m) = (τ_d / (2π)^d) m^{d/2}` of spinless fermions with Fermi energy `m ≥ 0` in `ℝ^d`. -/
def fermiDensity (d : Dim) (m : ℝ) : ℝ :=
  (unitBallVol d / (2 * Real.pi) ^ d.toNat) * m ^ (d.toReal / 2)

/-- The constant `κ_d > 0` satisfying `L_{1,d} κ_d^{1 + d/2} = a`, where `a` is the limiting maximum singlet sum per site. -/
def kappaConst (d : Dim) : ℝ :=
  (exchangeDensity d.toNat / fermiL1 d) ^ (2 / (d.toReal + 2))

/-- The critical scaled hole density `ρ_* = ϱ(κ_d)`. -/
def rhoStarConst (d : Dim) : ℝ :=
  fermiDensity d (kappaConst d)
end Constants
/-- Probability of occupation basis configuration `S` in a density operator `ρ`. -/
def basisProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (S : Finset ι) : ℝ :=
  (⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ).re
end HubbardFerro
namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardFerro
/-- Canonical sequence of even sides. -/
def side (n : ℕ) : ℕ := 2 * n + 4

/-- The q-by-...-by-q half-open lattice cube based at z, with periodic wrap. -/
def cube {D L : ℕ} [NeZero L] (q : ℕ) (z : Site D L) : Finset (Site D L) :=
  Finset.univ.filter fun y => ∀ j, (y j - z j).val < q
def rounded (d : Dim) (δ : ℝ) (n : ℕ) := ⌊δ * (torusSites d (side n) : ℝ)⌋₊
end WeakExchange
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace

abbrev V (d : Dim) (L : ℕ) := Site d.toNat L
abbrev Vec (d : Dim) (L : ℕ) [NeZero L] := Fock (V d L × Fin 2)
abbrev Op (d : Dim) (L : ℕ) [NeZero L] := Module.End ℂ (Vec d L)
abbrev SetOfSites (d : Dim) (L : ℕ) := Finset (V d L)

/-- Centering adds Uh/2 to the energy in this sector. The subtraction in
torusX cancels exactly that term as well as the kinetic band edge. -/
def hubExcess (d : Dim) (U : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := ⟨by assumption⟩
    torusX d L U h / (torusSites d L : ℝ)

/-- Convergence along every sequence of even torus sides at least four
tending to infinity, with physical hole counts and convergent density. -/
def HasLimit (d : Dim) (f : ℕ → ℕ → ℝ) (e : ℝ → ℝ) : Prop :=
  ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ L h : ℕ → ℕ,
    (∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n)) →
    Tendsto L atTop atTop →
    Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 δ) →
    Tendsto (fun n => f (L n) (h n)) atTop (𝓝 (e δ))

/-- Upper thermodynamic envelope on the canonical even tori. Statements
about the physical limit separately require convergence to this function. -/
def hubEnergy (d : Dim) (U δ : ℝ) : ℝ :=
  limsup (fun n => hubExcess d U (side n) (rounded d δ n)) atTop

/-- Signed missing charge. A doubly occupied site contributes minus one. -/
def missing {d : Dim} {L : ℕ} [NeZero L] (B : SetOfSites d L)
    (X : Finset (V d L × Fin 2)) : ℝ :=
  (B.card : ℝ) - (X.filter fun p => p.1 ∈ B).card

/-- A nonempty family of pairwise disjoint cubes covering at least
a fraction 1 - ε of the sites. -/
def Division {d : Dim} {L : ℕ} [NeZero L] (ε : ℝ) (q : ℕ) (O : SetOfSites d L) : Prop :=
  O.Nonempty ∧ (O : Set (V d L)).PairwiseDisjoint (cube q) ∧
  (1 - ε) * (torusSites d L : ℝ) ≤ (O.biUnion (cube q)).card

abbrev Occupation (d : Dim) (L : ℕ) := Finset (V d L × Fin 2)
end FixedU

namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

/-- Critical density in units of holes per lattice site. -/
def critical (d : Dim) (U : ℝ) : ℝ := rhoStarConst d * polaronR d U ^ (-d.toReal)

end ExactHubbard

namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open ExactHubbard
open scoped Classical

/-- Exact linearity on a closed interval beginning at zero. -/
def Ray (e : ℝ → ℝ) (m r : ℝ) : Prop := ∀ x ∈ Set.Icc (0:ℝ) r, e x = m*x

def DensityLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ᶠ U : ℝ in atTop,
    HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      ∃ m : ℝ, Ray (hubEnergy d U) m ((1-ν) * critical d U)

/-- Excess energy per scaled volume of R^d sites, measured in energy units R^(−2).
Here ρ is the number of holes per scaled volume. -/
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

-- Use the same witnesses for the numerals as in the separate model file.
local instance SharpLaw._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance Both._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2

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

/-- Theorem 1.1 in both dimensions, with the thresholds and interval of `DensityLaw`. -/
def theorem_1_1 : Prop := ∀ d : Dim, DensityLaw d

/-- Corollary 1.2 in both dimensions, with `SharpLaw` at large repulsion. -/
def corollary_1_2 : Prop := ∀ d : Dim, SharpLaw d

/-- Theorem 1.3 in both dimensions, under the hypotheses in `CubeLaw`. -/
def theorem_1_3 : Prop := ∀ d : Dim, CubeLaw d

/-- Theorem 7.1 in both dimensions, with the intervals of `ScaledLaw` and `DensityLaw`. -/
def theorem_7_1 : Prop := ∀ d : Dim, ScaledLaw d ∧ DensityLaw d

/-- Theorem 1.1. In dimensions two and three, for 0 < ν < 1 and sufficiently
large fixed U depending on ν and d, the limit exists for densities in [0,1].
It is linear from zero through (1−ν) times the critical density. -/
theorem linearity : theorem_1_1 := by
  sorry

/-- Corollary 1.2. In dimensions two and three at sufficiently large U, the
largest endpoint of linearity from zero in [0,1] is positive and attained.
The scaled slope and endpoint have the limits in SharpLaw as U grows. -/
theorem endpoints : corollary_1_2 := by
  sorry

/-- Theorem 1.3. In dimensions two and three fix 0 < ν < 1, take U
sufficiently large depending on ν and d and let ε > 0. At every sufficiently
large scale t, uniformly in U, there exists ℓ in [t,2t] with positive integral side ℓR.
On every sufficiently large even torus, for each ground state at density
h/N from zero through (1−ν) times the critical density and each nonempty
disjoint division of coverage at least 1−ε, one translation gives both
expected fraction bounds of Both. -/
theorem spatial_fractions : theorem_1_3 := by
  sorry

/-- Theorem 7.1. In dimensions two and three for 0 < ν < 1 and sufficiently
large fixed U, linearity from zero through (1−ν)ρ_* in scaled units and
through (1−ν)ρ_* R^(−d) in physical units. -/
theorem scaled_linearity : theorem_7_1 := by
  sorry

end FromZero
