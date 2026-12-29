-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedSignal
public import FromZero.LossTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {X : Config A} {π : Pairs A}

def seedAvg (W : Weights A) (X : Config A) (π : Pairs A) (f : Config A → ℝ) :=
  ∑ P ∈ π.powerset, ∑ H ∈ (marks X π).powerset,
    bernoulli (fun p => W.seed.pair p.1 p.2) π P *
    bernoulli W.seed.single (marks X π) H * f (seedSet P H)

lemma seedAvg_mono (hs : W.seed.bounded) {f g : Config A → ℝ}
    (h : ∀ P ⊆ π, ∀ H ⊆ marks X π, f (seedSet P H) ≤ g (seedSet P H)) :
    seedAvg W X π f ≤ seedAvg W X π g :=
  Finset.sum_le_sum fun P hp => Finset.sum_le_sum fun H hh =>
    mul_le_mul_of_nonneg_left (h P (Finset.mem_powerset.mp hp) H (Finset.mem_powerset.mp hh))
      (mul_nonneg (bernoulli_nonneg (fun p : A × A => hs.2 p.1 p.2) _ _) (bernoulli_nonneg hs.1 _ _))

lemma seedAvg_const (W : Weights A) (X : Config A) (π : Pairs A) (c : ℝ) :
    seedAvg W X π (fun _ => c) = c := by
  simp only [seedAvg,← Finset.sum_mul,← Finset.mul_sum,bernoulli_sum,mul_one,one_mul]

lemma seedAvg_mul (W : Weights A) (X : Config A) (π : Pairs A) (c : ℝ) (g : Config A → ℝ) :
    seedAvg W X π (fun S => c * g S) = c * seedAvg W X π g := by
  simp only [seedAvg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma seedAvg_sub (W : Weights A) (X : Config A) (π : Pairs A) (f g : Config A → ℝ) :
    seedAvg W X π (fun S => f S - g S) = seedAvg W X π f - seedAvg W X π g := by
  simp only [seedAvg,mul_sub,Finset.sum_sub_distrib]

lemma mean_seedAvg (W : Weights A) (X : Config A) (π : Pairs A) (f : Pairs A → Config A → ℝ) :
    mean W X false (fun ρ => seedAvg W X π (f ρ)) =
      seedAvg W X π (fun S => mean W X false (fun ρ => f ρ S)) := by
  simp_rw [seedAvg,mean_sum,mean_mul]

lemma start_as_mean (W : Weights A) (X : Config A) (f : Pairs A → Config A → ℝ) :
    startMean W X f = mean W X false (fun π => seedAvg W X π (f π)) := rfl

lemma seedAvg_prob_sum (W : Weights A) (hπ : Valid X π) (g : Config A → ℝ) :
    (∑ T ∈ X.powerset, seedAvg W X π (fun S => ind (S = T)) * g T) =
      seedAvg W X π g := by
  simp only [seedAvg,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H hH => ?_
  have h := Finset.mem_powerset.mpr
    (seedSet_subset hπ (Finset.mem_powerset.mp hP) (Finset.mem_powerset.mp hH))
  simp [ind,h]

def tiltedStart (W : Weights A) (X : Config A) (w : Pairs A → ℝ) (T : Config A) :=
  mean W X false fun π => w π * seedAvg W X π (fun S => ind (S = T))

lemma tiltedStart_sum (W : Weights A) (X : Config A) (w : Pairs A → ℝ) (g : Config A → ℝ) :
    (∑ T ∈ X.powerset, tiltedStart W X w T * g T) =
    mean W X false (fun π => w π * seedAvg W X π g) := by
  simp only [tiltedStart,← mean_push,← mean_sum]
  refine mean_congr_valid W _ _ fun π hπ => ?_
  rw [← seedAvg_prob_sum W hπ g,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma startProb_sum (W : Weights A) (X : Config A) (g : Config A → ℝ) :
    (∑ T ∈ X.powerset, startProb W X T * g T) =
      startMean W X (fun _ T => g T) := by
  simpa only [tiltedStart,one_mul,startProb,start_as_mean] using
    tiltedStart_sum W X (fun _ => 1) g

lemma startProb_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X) :
    ∑ T ∈ X.powerset, startProb W X T = 1 := by
  simpa only [mul_one,startMean_const W (partition_pos W hw hs ha false)] using
    startProb_sum W X (fun _ => 1)

lemma seedAvg_prob_nonneg (hs : W.seed.bounded) (X : Config A) (π : Pairs A) (T : Config A) :
    0 ≤ seedAvg W X π (fun S => ind (S = T)) := by
  rw [← seedAvg_const W X π 0]
  apply seedAvg_mono hs
  intro _ _ _ _
  unfold ind
  split <;> simp

lemma startProb_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    (T : Config A) : 0 ≤ startProb W X T := by
  rw [← mean_const W (partition_pos W hw hs ha false) 0,startProb,start_as_mean]
  exact mean_mono_valid W hw hs ha false (fun π _ => seedAvg_prob_nonneg hs X π T)

end FromZero.Match
