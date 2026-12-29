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

open FixedU.BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

def fourShift (t : V d L) := ∃ u : V d L, t = 4 • u

def periodic (A : Family d L) : Prop :=
  ∀ (t : V d L), fourShift (d := d) t → ∀ u, Spin.shiftSigns (d := d) t u →
    ∀ S, Spin.Transports (Spin.shiftO (d := d) t) u (A S) (A (Spin.shiftS (d := d) t S))

structure Potential (d : Dim) (L : ℕ) [NeZero L] where
  short : Family d L
  tail : Family d L

def Potential.good (Z : Potential d L) (U C₀ ε : ℝ) (s₀ : ℕ) : Prop :=
  Local Z.short ∧ Hermitian Z.short ∧ periodic Z.short ∧
  Local Z.tail ∧ Hermitian Z.tail ∧ periodic Z.tail ∧
  (∀ S, (3 < S.card → Z.short S = 0) ∧ onorm (d := d) (Z.short S) ≤ C₀ * exchangeJ U ∧
     Commute (Z.short S) (localDoublons S) ∧
     ∀ ψ : Vec d L, localDoublons (d := d) S ψ = 0 →
       localVacancies (d := d) S ψ = 0 → Z.short S ψ = 0) ∧
  (∀ S, s₀ < S.card → Z.tail S = 0) ∧
  ∀ x : V d L, (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (Z.tail S) else 0)
    ≤ ε * exchangeJ U

def Potential.ham (Z : Potential d L) (U : ℝ) : Op d L :=
  (U:ℂ) • D d L + total (Z.short + Z.tail) + ((1:ℂ)/2) •
    ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
      bondHopD (d := d) x y - (exchangeJ U : ℂ) • singletOp x y else 0

abbrev RotationAt (d : Dim) (L : ℕ) [NeZero L] := Vec d L ≃ₗᵢ[ℂ] Vec d L

def Layer (A : Family d L) : Prop :=
  Local A ∧ (∀ S, LinearMap.adjoint (A S) = -(A S) ∧ (A S ≠ 0 → S.card ≤ 3)) ∧
    ∀ S T, A S ≠ 0 → A T ≠ 0 → S ≠ T → Disjoint S T

def Realization (Y : RotationAt d L) (Z : Potential d L) (U C : ℝ) (depth : ℕ) : Prop :=
  (∃ A : ℕ → Family d L, ∃ n < depth, (∀ i ≤ n, Layer (A i)) ∧
    Y.toContinuousLinearEquiv.toContinuousLinearMap = unitaryProduct A n) ∧
  conjugate Y (hubbardModelOp (torusGraph d.toNat L) U) = Z.ham U ∧
  (∀ k, ∀ ψ : Vec d L, Y ψ ∈ electronSector (V d L × Fin 2) k ↔
    ψ ∈ electronSector (V d L × Fin 2) k) ∧
  (∀ (t : V d L), fourShift (d := d) t → ∀ u, Spin.shiftSigns (d := d) t u →
    ∀ ψ, Y (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
      Spin.pull (Spin.shiftO (d := d) t) u (Y ψ)) ∧
  ∀ (χ : V d L → ℝ) (Δ : ℝ), 0 ≤ Δ → (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
    (∀ x y, (torusGraph d.toNat L).Adj x y → |χ x - χ y| ≤ Δ) →
    onorm (d := d) (conjugate Y (smoothCharge χ) - smoothCharge χ) ≤
      C/U * Δ * (variationSet χ).card

def CircuitLaw (d : Dim) : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 4 ≤ C ∧ ∃ s₀ depth : ℕ, 3 ≤ s₀ ∧
    ∀ U ≥ C, ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L →
      ∃ Y : RotationAt d L, ∃ Z : Potential d L,
        Z.good U C₀ (C/U) s₀ ∧ Realization (d := d) Y Z U C depth

end FromZero
