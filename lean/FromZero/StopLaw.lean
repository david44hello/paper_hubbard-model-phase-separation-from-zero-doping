-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X : Config A} {W : Weights A} {R : Rule A}

def atHorizon (W : Weights A) (X : Config A) (j : ℕ) (T : Config A) :=
  startMean W X (fun _ S => future W X (fun U => ind (U = T)) j (firstRule S))

def exitProb (W : Weights A) (X T : Config A) :=
  ∑' j : ℕ, (1/2:ℝ)^(j+1) * atHorizon W X j T

def continuation (W : Weights A) (X : Config A) (R : Rule A) (T : Config A) :=
  ∑' j : ℕ, (1/2:ℝ)^(j+1) * future W X (fun U => ind (U = T)) j R

lemma future_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (j : ℕ) (g : Config A → ℝ) (hg : ∀ S ⊆ X, g S ∈ Set.Icc (0:ℝ) 1) :
    future W X g j R ∈ Set.Icc (0:ℝ) 1 := by
  induction j generalizing R with
  | zero => exact hg _ hr.2.1
  | succ j ih =>
    rw [future,stepMean]
    refine mean_mem_Icc_valid W hw hs hr.2.2.1 R.a fun π hπ =>
      mean_mem_Icc_valid W hw hs hr.2.2.2 R.b fun τ hτ => ?_
    have hr' := (grow_properties hr hπ hτ).2.2.2.2
    obtain ⟨h₁,h₂⟩ := ih (hr' true)
    obtain ⟨h₃,h₄⟩ := ih (hr' false)
    constructor <;> linarith

lemma first_valid (ha : allowed X) {π : Pairs A} (hπ : Valid X π) {P : Pairs A}
    (hp : P ⊆ π) {H : Finset A} (hh : H ⊆ marks X π) :
    (firstRule (seedSet P H)).valid X :=
  ⟨Finset.empty_subset _,seedSet_subset hπ hp hh,allowed_sdiff_seedSet hπ hp hh,
    by simpa only [firstRule,Finset.sdiff_empty] using ha⟩

lemma start_rule_mono (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    {f g : Config A → ℝ}
    (h : ∀ T, (firstRule T).valid X → f T ≤ g T) :
    startMean W X (fun _ T => f T) ≤ startMean W X (fun _ T => g T) := by
  rw [start_as_mean,start_as_mean]
  exact mean_mono_valid W hw hs ha false fun π hπ =>
    seedAvg_mono hs fun P hp H hh => h _ (first_valid ha hπ hp hh)

lemma atHorizon_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    (j : ℕ) (T : Config A) : atHorizon W X j T ∈ Set.Icc (0:ℝ) 1 := by
  have hz := partition_pos W hw hs ha false
  have h (S : Config A) (hS : (firstRule S).valid X) :=
    future_unit hw hs hS j (fun U => ind (U = T)) (fun U _ => by unfold ind; split <;> simp)
  constructor
  · rw [← startMean_const W hz 0,atHorizon]
    exact start_rule_mono hw hs ha fun S hS => (h S hS).1
  rw [← startMean_const W hz 1,atHorizon]
  exact start_rule_mono hw hs ha fun S hS => (h S hS).2

lemma atHorizon_summable (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    (T : Config A) :
    Summable (fun j : ℕ => (1/2:ℝ)^(j+1) * atHorizon W X j T) := by
  refine Summable.of_nonneg_of_le ?_ ?_ stopped_weights_hasSum.summable
  · exact fun j => mul_nonneg (by positivity) (atHorizon_unit hw hs ha j T).1
  exact fun j => mul_le_of_le_one_right (by positivity) (atHorizon_unit hw hs ha j T).2

theorem exitProb_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    (T : Config A) : 0 ≤ exitProb W X T :=
  tsum_nonneg fun j => mul_nonneg (by positivity) (atHorizon_unit hw hs ha j T).1

lemma future_linear (W : Weights A) (X : Config A) (j : ℕ) (R : Rule A)
    (g : Config A → ℝ) :
    (∑ T : Config A, future W X (fun U => ind (U = T)) j R * g T) = future W X g j R := by
  induction j generalizing R with
  | zero => simp [future,ind]
  | succ j ih =>
    simp only [future,step_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [mul_assoc,div_mul_eq_mul_div,add_mul,← Finset.mul_sum,← Finset.sum_div,
      Finset.sum_add_distrib,ih]

lemma start_dot (W : Weights A) (X : Config A) {ι : Type} (D : Finset ι)
    (f : ι → Config A → ℝ) (g : ι → ℝ) :
    (∑ i ∈ D, startMean W X (fun _ S => f i S) * g i) =
      startMean W X (fun _ S => ∑ i ∈ D, f i S * g i) := by
  simp_rw [← startProb_sum W X,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma exitProb_mean (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    (g : Config A → ℝ) :
    (∑ T : Config A, exitProb W X T * g T) =
      ∑' j : ℕ, (1/2:ℝ)^(j+1) * startMean W X (fun _ S => future W X g j (firstRule S)) := by
  simp only [exitProb,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun T _ => (atHorizon_summable hw hs ha T).mul_right (g T))]
  refine tsum_congr fun j => ?_
  simp only [mul_assoc,← Finset.mul_sum,atHorizon]
  rw [start_dot]
  simp_rw [future_linear]

theorem exitProb_doubles (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X) :
    (∑ T : Config A, exitProb W X T * (doubles T).card) = stopped W X :=
  exitProb_mean hw hs ha (fun T => (doubles T).card)

end FromZero.Match
