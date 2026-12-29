-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RemovalLaw
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X : Config A} {W : Weights A} {R : Rule A}

private lemma future_ind_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (j : ℕ) (T : Config A) :
    future W X (fun U => ind (U = T)) j R ∈ Set.Icc (0:ℝ) 1 :=
  future_unit hw hs hr j (fun U => ind (U = T))
    (fun _ _ => by unfold ind; split <;> simp)

/-- The geometric weights majorize the contribution at each horizon. -/
lemma continuation_summable (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (T : Config A) :
    Summable (fun j : ℕ => (1/2:ℝ)^(j+1) *
      future W X (fun U => ind (U = T)) j R) := by
  refine Summable.of_nonneg_of_le ?_ ?_ stopped_weights_hasSum.summable
  · exact fun j => mul_nonneg (by positivity) (future_ind_unit hw hs hr j T).1
  exact fun j => mul_le_of_le_one_right (by positivity) (future_ind_unit hw hs hr j T).2

theorem continuation_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) :
    ∑ T, continuation W X R T = 1 := by
  have h (j : ℕ) :
      (∑ T : Config A, future W X (fun U => ind (U = T)) j R) = 1 := by
    have hc := horizon_const hw hs hr j (c := 1) (g := fun _ => 1)
      (fun _ _ => rfl)
    simpa only [mul_one] using (future_linear W X j R (fun _ => 1)).trans hc
  unfold continuation
  rw [← Summable.tsum_finsetSum (fun T _ => continuation_summable hw hs hr T)]
  simp_rw [← Finset.mul_sum,h,mul_one,stopped_weights_hasSum.tsum_eq]

theorem continuation_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (T : Config A) : 0 ≤ continuation W X R T :=
  tsum_nonneg fun j => mul_nonneg (by positivity) (future_ind_unit hw hs hr j T).1

/-- Every growth with nonzero probability gives valid rules for both
choices of the next matching. -/
lemma stepProb_next_valid (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) {U : Config A} (hu : stepProb W X R U ≠ 0) (i : Bool) :
    (R.next U i).valid X := by
  by_contra hn
  apply hu
  refine le_antisymm ?_ (stepProb_nonneg hw hs hr U)
  rw [stepProb,← step_const hw hs hr 0]
  apply step_mono hw hs hr
  intro π hπ τ hτ
  have hne : grow R.S R.prior π τ ≠ U := by
    intro he
    apply hn
    rw [← he]
    exact (grow_properties hr hπ hτ).2.2.2.2 i
  simp [ind,hne]

/-- Every initial set with nonzero probability gives a valid first rule. -/
lemma startProb_first_valid (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) {S : Config A} (hS : startProb W X S ≠ 0) :
    (firstRule S).valid X := by
  by_contra hn
  apply hS
  refine le_antisymm ?_ (startProb_nonneg hw hs ha S)
  rw [startProb,← startMean_const W (partition_pos W hw hs ha false) 0]
  refine start_rule_mono hw hs ha (f := fun U => ind (U = S)) (g := fun _ => 0) ?_
  intro U hU
  have hne : U ≠ S := fun he => hn (he ▸ hU)
  simp [ind,hne]

/-- Exchange the geometric series with a finite weighted sum. Convergence
of the individual series is needed only on the support of the weights. -/
private lemma geometric_finset_mean {ι : Type} (D : Finset ι)
    (p : ι → ℝ) (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (h : ∀ i, p i ≠ 0 → HasSum (fun j : ℕ => (1/2:ℝ)^(j+1) * f j i) (g i)) :
    (∑' j : ℕ, (1/2:ℝ)^(j+1) * ∑ i ∈ D, p i * f j i) =
      ∑ i ∈ D, p i * g i := by
  have hp (i : ι) :
      HasSum (fun j : ℕ => p i * ((1/2:ℝ)^(j+1) * f j i)) (p i * g i) := by
    by_cases hi : p i = 0
    · simp only [hi,zero_mul]
      exact hasSum_zero
    exact (h i hi).mul_left (p i)
  calc
    _ = ∑' j : ℕ, ∑ i ∈ D, p i * ((1/2:ℝ)^(j+1) * f j i) := by
      refine tsum_congr fun j => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ i ∈ D, p i * g i := by
      rw [Summable.tsum_finsetSum (fun i _ => (hp i).summable)]
      exact Finset.sum_congr rfl fun i _ => (hp i).tsum_eq

/-- Separate immediate stopping from one further step. -/
private lemma geometric_split (f : ℕ → ℝ)
    (hf : Summable (fun j : ℕ => (1/2:ℝ)^(j+1) * f j)) :
    (∑' j : ℕ, (1/2:ℝ)^(j+1) * f j) =
      (1/2:ℝ) * f 0 + (1/2:ℝ) * ∑' j : ℕ, (1/2:ℝ)^(j+1) * f (j+1) := by
  rw [hf.tsum_eq_zero_add,← tsum_mul_left]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp
  refine tsum_congr fun j => ?_
  rw [pow_succ' (1/2:ℝ) (j+1),mul_assoc]

theorem continuation_step (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (T : Config A) :
    continuation W X R T = (1/2:ℝ) * ind (R.S = T) +
      (1/2:ℝ) * stepMean W X R (fun _ _ U =>
        (continuation W X (R.next U true) T + continuation W X (R.next U false) T)/2) := by
  let g : Config A → ℝ := fun U => ind (U = T)
  refine (geometric_split (fun j => future W X g j R)
    (continuation_summable hw hs hr T)).trans ?_
  refine congrArg (fun x : ℝ => (1/2:ℝ) * ind (R.S = T) + (1/2:ℝ) * x) ?_
  simp_rw [future,← step_prob_sum hw hs hr]
  refine geometric_finset_mean X.powerset (stepProb W X R)
    (fun j U =>
      (future W X g j (R.next U true) + future W X g j (R.next U false))/2)
    (fun U =>
      (continuation W X (R.next U true) T + continuation W X (R.next U false) T)/2) ?_
  intro U hU
  have h (i : Bool) :
      HasSum (fun j : ℕ => (1/2:ℝ)^(j+1) * future W X g j (R.next U i))
        (continuation W X (R.next U i) T) :=
    (continuation_summable hw hs (stepProb_next_valid hw hs hr hU i) T).hasSum
  simp only [← mul_div_assoc,mul_add]
  simpa only [div_eq_mul_inv,Pi.add_apply] using
    ((h true).add (h false)).mul_right (2:ℝ)⁻¹

theorem exit_initial (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (T : Config A) :
    exitProb W X T = startMean W X (fun _ S => continuation W X (firstRule S) T) := by
  simp_rw [exitProb,atHorizon,← startProb_sum W X]
  refine geometric_finset_mean X.powerset (startProb W X)
    (fun j S => future W X (fun U => ind (U = T)) j (firstRule S))
    (fun S => continuation W X (firstRule S) T) ?_
  intro S hS
  exact (continuation_summable hw hs (startProb_first_valid hw hs ha hS) T).hasSum

end FromZero.Match
