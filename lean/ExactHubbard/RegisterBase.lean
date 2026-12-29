-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EmptyInterior
public import ExactHubbard.MeanDefect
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
def coord (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) (i : ι) : CWave d L :=
  fun a => f a i

def normShadow (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) : Wave d L :=
  fun a => ‖f a‖

lemma shadow_nsq (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) :
    nsq (normShadow f) = nsq f := by simp [nsq,normShadow]

lemma shadow_occ (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) (A : Region d L) :
    occupation d A (normShadow f) = occupation d A f := by simp [occupation,normShadow]

lemma sum_mass (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) :
    ∑ i, nsq (coord f i) = nsq f := by
  unfold nsq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (PiLp.norm_sq_eq_of_L2 _ (f a)).symm

lemma sum_weight {q : ℕ} (D : WeakExchange.Grid d L q) (J : ℝ)
    (f : TJConf (Sites d L) → EuclideanSpace ℂ ι) (A : Region d L) :
    (∑ i, Outside.cubeWeight D J (normWave (coord f i)) A) =
      Outside.cubeWeight D J (normShadow f) A := by
  unfold Outside.cubeWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_add_distrib,normWave_nsq,sum_mass,shadow_nsq]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [normWave,normShadow,norm_norm,← Finset.mul_sum]
  rw [PiLp.norm_sq_eq_of_L2]; rfl

open WeakExchange.Outside
variable (f : TJConf (Sites d L) → EuclideanSpace ℂ ι)

lemma weight_occupation (u : Sites d L → ℝ) :
    ∑ i, weightedOccupation u (coord f i) = weightedOccupation u f := by
  simp only [weightedOccupation_eq_blockCount]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  rfl

lemma weight_kinetic (R : ℝ) (u : Sites d L → ℝ) :
    ∑ i, weightedKinetic d R u (coord f i) = weightedKinetic d R u f := by
  unfold weightedKinetic
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold weightedOrdCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η e.1 = none
  · by_cases hy : η e.2 = none <;> simp only [hx,hy,ite_false,ite_true,← Finset.mul_sum]
    · rw [PiLp.norm_sq_eq_of_L2 (x := f η)]; rfl
    · rw [PiLp.norm_sq_eq_of_L2 (x := u e.2 • f (swapAt e.1 e.2 η) -
        (u e.1 * holeSign (stdSign _) e.1 e.2 η) • f η)]; rfl
  simp [hx]

end ExactHubbard.Coherent
