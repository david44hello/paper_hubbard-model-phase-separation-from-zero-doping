-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProjection
public import FromZero.GrowProperties
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {R : Rule A} {X : Config A}

lemma grow_subset (hr : R.valid X) {π τ : Pairs A} (hp : Valid (X \ R.S) π)
    (ht : Valid (X \ R.prior) τ) : grow R.S R.prior π τ ⊆ X :=
  (grow_properties hr hp ht).2.1

lemma step_mono (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    {f g : Pairs A → Pairs A → Config A → ℝ}
    (h : ∀ π, Valid (X \ R.S) π → ∀ τ, Valid (X \ R.prior) τ →
      f π τ (grow R.S R.prior π τ) ≤ g π τ (grow R.S R.prior π τ)) :
    stepMean W X R f ≤ stepMean W X R g :=
  mean_mono_valid W hw hs hr.2.2.1 R.a fun π hp =>
    mean_mono_valid W hw hs hr.2.2.2 R.b (h π hp)

lemma step_const (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (c : ℝ) : stepMean W X R (fun _ _ _ => c) = c := by
  simp_rw [stepMean,mean_const W (partition_pos W hw hs hr.2.2.2 R.b),
    mean_const W (partition_pos W hw hs hr.2.2.1 R.a)]

lemma stepProb_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (T : Config A) : 0 ≤ stepProb W X R T := by
  rw [← step_const hw hs hr 0,stepProb]
  apply step_mono hw hs hr
  intro π _ τ _
  unfold ind
  split <;> simp

lemma step_prob_sum (_hw : ∀ x y, 0 < W.w x y) (_hs : W.seed.bounded) (hr : R.valid X)
    (f : Config A → ℝ) :
    (∑ T ∈ X.powerset, stepProb W X R T * f T) = stepMean W X R (fun _ _ T => f T) := by
  simp only [stepProb,step_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have h := Finset.mem_powerset.mpr
    (grow_subset hr (Finset.mem_filter.mp hπ).2 (Finset.mem_filter.mp hτ).2)
  simp [ind,h]

lemma stepProb_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X) :
    (∑ T ∈ X.powerset, stepProb W X R T) = 1 := by
  simpa only [mul_one,step_const hw hs hr] using step_prob_sum hw hs hr (fun _ => 1)

omit [Fintype A] [DecidableEq A] in
lemma affinity_loss_le {p q : Config A → ℝ} (f : Config A → Config A)
    (hp : ∀ T, 0 ≤ p T) (hq : ∀ T, 0 ≤ q T)
    (h : ∑ T ∈ X.powerset, p T = 1) {C : ℝ}
    (htest : ∀ g : Config A → ℝ, (∀ T, g T ∈ Set.Icc (0:ℝ) 1) →
      (∑ T ∈ X.powerset, p T * g T) - (∑ T ∈ X.powerset, q (f T) * g T) ≤ C) :
    loss X f p q ≤ C := by
  let g := fun T => ind (q (f T) ≤ p T)
  have hg (T : Config A) : g T ∈ Set.Icc (0:ℝ) 1 := by
    unfold g ind
    split <;> simp
  refine le_trans ?_ (htest g hg)
  rw [loss,← h,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  have he : min (p T) (q (f T)) ≤ Real.sqrt (p T * q (f T)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hp _) (hq _)) (hp _)
  by_cases hq : q (f T) ≤ p T
  · rw [min_eq_right hq] at he
    simp only [g,ind,ite_eq_left hq,mul_one]
    exact sub_le_sub_left he _
  rw [min_eq_left (le_of_not_ge hq)] at he
  simp only [g,ind,ite_eq_right hq,mul_zero,sub_self]
  exact sub_nonpos.mpr he

end FromZero.Match
