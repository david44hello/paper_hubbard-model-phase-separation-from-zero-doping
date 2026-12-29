-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThreeRegions
public import FixedU.ReadCost
public import WeakExchange.JointStateWeights
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open Join Leaf Restore
variable {d : Dim} {L : ℕ} [NeZero L] {U a₀ μ p C₀ ε B : ℝ} {Z : Interaction d}
    {f f' Ξ : Ensemble d L} {I J : SetOfSites d L}

def layerEnergy (Ξ : Ensemble d L) (U a₀ μ : ℝ) (A : SetOfSites d L) :=
  incident Ξ U A + a₀ * regionVol (d := d) U A - μ * Ξ.avg (localVacancies A)

lemma atom_layer (U a₀ μ : ℝ) (A : SetOfSites d L)
    (h : ∀ x ∈ A, Ξ.avg (doubleOp x) = 0) (κ : V d L → ℝ) :
    ∑ x ∈ A, atom Ξ U a₀ μ κ x =
      a₀ * regionVol (d := d) U A - μ * Ξ.avg (localVacancies A) := by
  have h₁ : Ξ.avg (localDoublons A) = 0 := by
    rw [localDoublons,avg_sum]; exact Finset.sum_eq_zero h
  have h₂ : (∑ x ∈ A, κ x * Ξ.avg (doubleOp x)) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [h x hx,mul_zero]
  rw [atom_sum,h₁,h₂,chargeOp,avg_sub,h₁]
  ring

lemma avg_identity (f : Ensemble d L) : f.avg 1 = 1 := by
  simp only [Ensemble.avg,expect_one (d := d),f.unit]

def layerTest (U a μ : ℝ) (A : SetOfSites d L) : Op d L :=
  (∑ x, ∑ y, if x ∈ A ∨ y ∈ A then
    if (torusGraph d.toNat L).Adj x y then ((polaronR d U^2 / 2:ℝ):ℂ) • bondEnergy U x y else 0
    else 0) + ((a * regionVol (d := d) U A:ℝ):ℂ) • (1 : Op d L) - (μ:ℂ) • localVacancies A

lemma layer_avg (U a μ : ℝ) (A : SetOfSites d L) (f : Ensemble d L) :
    f.avg (layerTest (d := d) U a μ A) = layerEnergy f U a μ A := by
  simp only [layerTest,avg_sub,avg_real,avg_add,avg_identity,avg_sum,mul_one,layerEnergy,Restore.incident]
  congr 2
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    unfold link
    split_ifs <;> simp only [avg_real,avg_zero]

end ExactHubbard.Coherent
