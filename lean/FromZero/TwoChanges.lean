-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Seen
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A} {X B : Config A}
    {R : Rule A} {K : ℝ} {q : Bool} {w v : Pairs A → ℝ}

lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · simp [ind,hp,h hp]
  by_cases hq : Q <;> simp [ind,hp,hq]

def signalStep (W : Weights A) (X B : Config A) (R : Rule A) (q i : Bool)
    (π τ : Pairs A) (T : Config A) :=
  stepMean W X (R.next T i) fun p r U => ind (signal B q π τ p r U)

lemma signalStep_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (B : Config A) (q i : Bool) {π τ : Pairs A} (hπ : Valid (X \ R.S) π)
    (hτ : Valid (X \ R.prior) τ) :
    0 ≤ signalStep W X B R q i π τ (grow R.S R.prior π τ) := by
  have h := (grow_properties hr hπ hτ).2.2.2.2 i
  unfold signalStep
  rw [← step_const hw hs h 0]
  apply step_mono hw hs h
  intro p _ r _
  unfold ind
  split <;> simp

lemma step_factor (W : Weights A) (X : Config A) (R : Rule A) (k : ℝ)
    (f : Pairs A → Pairs A → Config A → ℝ) :
    stepMean W X R (fun π τ T => k * f π τ T) = k * stepMean W X R f := by
  simp_rw [stepMean,mean_pull]

lemma step_add (W : Weights A) (X : Config A) (R : Rule A)
    (f g : Pairs A → Pairs A → Config A → ℝ) :
    stepMean W X R (fun π τ T => f π τ T + g π τ T) =
      stepMean W X R f + stepMean W X R g := by
  simp_rw [stepMean,mean_plus]

lemma step_sub (W : Weights A) (X : Config A) (R : Rule A)
    (f g : Pairs A → Pairs A → Config A → ℝ) :
    stepMean W X R (fun π τ T => f π τ T - g π τ T) =
      stepMean W X R f - stepMean W X R g := by
  simp_rw [stepMean,mean_diff]

lemma switch_first (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (hw₁ : LocalRatio W (X \ R.S) B R.a K w)
    (hd : detects (X \ R.S) B q w) (hk : 1 ≤ K)
    (g : Config A → ℝ) (hg : ∀ T, |g T| ≤ 1) :
    stepMean W X R (fun π _ T => (1-w π)*g T) ≤
      K^2 * stepMean W X R (signalStep W X B R q false) := by
  let f := fun T (_ : Pairs A) => seenCost W X R.S B q R.a T
  have he : stepMean W X R (fun π _ T => (1-w π)*g T) ≤
      K * stepMean W X R (fun π τ T => f T τ (innerPart T π) (outerPart T π)) := by
    unfold stepMean
    rw [mean_swap,mean_swap (X := X \ R.S),← mean_pull]
    apply mean_mono_valid W hw hs hr.2.2.2 R.b
    intro τ hτ
    apply change_at_growth hw hs hr.2.2.1 hw₁ hd (fun π => grow R.S R.prior π τ) g hg
    · exact fun π hπ => (grow_properties hr hπ hτ).2.2.1
    intro π π' hπ hi
    exact grow_local R.S R.prior π τ π' τ (fun u hu v => or_congr (hi u hu v) Iff.rfl)
      (fun _ h _ he => grow_mem_of_linked hr hπ hτ he h)
  rw [fresh_left hw hs hr f,← step_factor] at he
  rw [← step_factor]
  refine he.trans (step_mono hw hs hr ?_)
  intro π hπ τ hτ
  have h := (grow_properties hr hπ hτ).2.2.2.2 false
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hk))
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : (2 : ℕ) ≠ 0)) (signalStep_nonneg hw hs hr B q false hπ hτ))
  unfold signalStep
  exact step_mono hw hs h
    (f := fun p r U => ind (seen B q (innerPart (grow R.S R.prior π τ) π) p r U))
    (g := fun p r U => ind (signal B q π τ p r U))
    (fun _ _ _ _ => ind_mono seen_left)

lemma switch_second (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (hw₁ : LocalRatio W (X \ R.S) B R.a K w)
    (hw₂ : LocalRatio W (X \ R.prior) B R.b K v)
    (hd : detects (X \ R.prior) B q v) (hk : 1 ≤ K)
    (g : Config A → ℝ) (hg : ∀ T, |g T| ≤ 1) :
    stepMean W X R (fun π τ T => w π * ((1-v τ)*g T)) ≤
      K^2 * stepMean W X R (signalStep W X B R q true) := by
  let f := fun T (_ : Pairs A) => seenCost W X R.prior B q R.b T
  have he : stepMean W X R (fun π τ T => w π * ((1-v τ)*g T)) ≤
      K^2 * stepMean W X R (fun π τ T => f T π (innerPart T τ) (outerPart T τ)) := by
    unfold stepMean
    rw [← mean_pull]
    apply mean_mono_valid W hw hs hr.2.2.1 R.a
    intro π hπ
    have hb := change_at_growth hw hs hr.2.2.2 hw₂ hd (grow R.S R.prior π) g hg
      (fun τ hτ => (grow_properties hr hπ hτ).2.2.2.1)
      (fun τ τ' hτ hi => grow_local R.S R.prior π τ π τ'
        (fun u hu v => or_congr Iff.rfl (hi u hu v))
        (fun _ h _ he => grow_mem_of_linked hr hπ hτ he h))
    rw [mean_pull,sq,mul_assoc]
    obtain ⟨h₁,h₂⟩ := hw₁.2.1 π hπ
    refine (mul_le_mul_of_nonneg_left hb h₁).trans
      (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (zero_le_one.trans hk) ?_))
    rw [← mean_const W (partition_pos W hw hs hr.2.2.2 R.b) 0]
    apply mean_mono_valid W hw hs hr.2.2.2 R.b
    intro τ _
    rw [← mean_const W (partition_pos W hw hs hr.2.2.2 R.b) 0]
    apply mean_mono_valid W hw hs hr.2.2.2 R.b
    intro ρ _
    unfold ind
    split <;> simp
  rw [fresh_right hw hs hr f] at he
  refine he.trans (mul_le_mul_of_nonneg_left (step_mono hw hs hr ?_) (sq_nonneg _))
  intro π hπ τ hτ
  have h := (grow_properties hr hπ hτ).2.2.2.2 true
  unfold signalStep
  exact step_mono hw hs h
    (f := fun p r U => ind (seen B q (innerPart (grow R.S R.prior π τ) τ) p r U))
    (g := fun p r U => ind (signal B q π τ p r U))
    (fun _ _ _ _ => ind_mono seen_right)

end FromZero.Match
