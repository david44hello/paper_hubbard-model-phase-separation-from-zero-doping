-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.WeightedVariation
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {X : Config A}

lemma two_mono_valid (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) {f g : Pairs A → Pairs A → ℝ}
    (h : ∀ π, Valid X π → ∀ τ, Valid X τ → f π τ ≤ g π τ) :
    two W X f ≤ two W X g :=
  mean_mono_valid W hw hs ha false fun π hπ => mean_mono_valid W hw hs ha false (h π hπ)

lemma two_jensen (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (f : Pairs A → Pairs A → ℝ) :
    (two W X f)^2 ≤ two W X (fun π τ => (f π τ)^2) := by
  let m := two W X f
  have h := two_mono_valid hw hs ha
    (f := fun π τ => 2*m*f π τ - m^2) (g := fun π τ => (f π τ)^2)
    (fun π _ τ _ => by linarith only [sq_nonneg (f π τ-m)])
  have hz := partition_pos W hw hs ha false
  simp_rw [two,mean_sub,mean_mul,mean_const W hz] at h
  change 2*m*m - m^2 ≤ two W X (fun π τ => (f π τ)^2) at h
  change m^2 ≤ _
  linarith

lemma two_sub (W : Weights A) (X : Config A) (f g : Pairs A → Pairs A → ℝ) :
    two W X (fun π τ => f π τ - g π τ) = two W X f - two W X g := by
  simp_rw [two,mean_sub]

lemma two_mul (W : Weights A) (X : Config A) (c : ℝ) (f : Pairs A → Pairs A → ℝ) :
    two W X (fun π τ => c * f π τ) = c * two W X f := by
  simp_rw [two,mean_mul]

theorem weighted_difference (h : 0 < partition W X false) (t N : Pairs A → ℝ) :
    two W X (fun π τ => t π * (N π - N τ)) =
      mean W X false (fun π => t π * N π) -
        mean W X false t * mean W X false N := by
  unfold two
  simp_rw [mul_sub,mean_sub,mean_const W h,mean_mul]
  rw [mul_comm (mean W X false t)]
  congr 1
  rw [← mean_mul]
  exact congrArg (mean W X false) (funext fun _ => mul_comm _ _)

lemma two_product_sum (W : Weights A) (X : Config A) (f : Pairs A → Pairs A → ℝ) :
    two W X f = (∑ p ∈ matchings X ×ˢ matchings X,
      weight W X false p.1 * weight W X false p.2 * f p.1 p.2) /
      partition W X false / partition W X false := by
  rw [Finset.sum_product]
  simp only [two,mean,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div,mul_assoc]

end FromZero.Match
