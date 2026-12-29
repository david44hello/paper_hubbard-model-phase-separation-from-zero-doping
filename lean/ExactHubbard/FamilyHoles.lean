-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Posterior
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette
open Outside (unifSiteLaw untruncBadCharge)
variable [Mesh] {q : ℕ} {R w τ η : ℝ} {Z : Region d L} {f : ι → CWave d L}
open Absorb
namespace FamilySample
variable (X : FamilySample l τ Z f)

def law (i : Fin X.n) : Law (Region d L) :=
  posterior l (X.v i) (mixRead l τ Z (X.v i) (X.s i) f) (X.ω i) (X.positive i)

def HolesExact : Prop :=
  ∀ w : Region d L → ℝ, X.ν.mean (fun i => (X.law i).mean w) =
    ∑ k, ∑ η, w (holes η) * ‖f k η‖^2

def indicator (Y : Region d L) (V : Region d L) := if V = Y then (1:ℝ) else 0

lemma holes_of_indicators (hτ : 0 < τ) (π : Law (Sites d L))
    (h : ∀ Y, X.Exact π (conditionalHoles l τ Z f (indicator Y))) : X.HolesExact := by
  have hh (Y : Region d L) :
      X.ν.mean (fun i => (X.law i).mean (indicator Y)) =
        ∑ k, ∑ η, indicator Y (holes η) * ‖f k η‖^2 := by
    rw [← mean_conditional l hτ π Z f (indicator Y),← h Y]
    simp only [avg,law,posterior_mean,conditionalHoles]
  intro w
  have hsum (V : Region d L) : ∑ Y, w Y * indicator Y V = w V := by simp [indicator]
  have hl (i : Fin X.n) : (X.law i).mean w =
      ∑ Y, w Y * (X.law i).mean (indicator Y) := by
    simp_rw [← Law.mean_scale,← Law.mean_sum,hsum]
  simp_rw [hl,Law.mean_sum,Law.mean_scale,hh,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul,hsum]

lemma raw_occ (D : WeakExchange.Grid d L q) (R : ℝ) (a : Sites d L) (i : Fin X.n) :
    cubeOcc (X.raw i) D R a =
      (X.law i).mean (fun Y => blockCount (D.χ a) Y / (rhoStarConst d * ((q:ℝ)/R)^d.toNat)) :=
  posterior_cube D R a _ _ _ (X.positive i)

end FamilySample

end ExactHubbard.Coherent
