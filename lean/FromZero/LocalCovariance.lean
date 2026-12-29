-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.AddDensity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X B : Config A} {π τ β : Pairs A} {f t : Pairs A → ℝ}

lemma two_antisymm (W : Weights A) (X : Config A)
    (s : Pairs A → Pairs A → Pairs A) (f : Pairs A → Pairs A → ℝ)
    (h : ∀ π τ, Valid X π → Valid X τ →
      Valid X (s π τ) ∧ s (s π τ) (s τ π) = π ∧
      weight W X false (s π τ) * weight W X false (s τ π) =
        weight W X false π * weight W X false τ ∧
      f (s π τ) (s τ π) = -f π τ) :
    two W X f = 0 := by
  let D := matchings X ×ˢ matchings X
  let e := fun p : Pairs A × Pairs A => (s p.1 p.2,s p.2 p.1)
  let F := fun p : Pairs A × Pairs A =>
    weight W X false p.1 * weight W X false p.2 * f p.1 p.2
  have hv (p : Pairs A × Pairs A) (hp : p ∈ D) : Valid X p.1 ∧ Valid X p.2 :=
    ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2,
      (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩
  have he : ∀ p ∈ D, e p ∈ D := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := hv p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h _ _ h₁ h₂).1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h _ _ h₂ h₁).1⟩⟩
  have hinv : ∀ p ∈ D, e (e p) = p := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := hv p hp
    exact Prod.ext (h _ _ h₁ h₂).2.1 (h _ _ h₂ h₁).2.1
  have hsum : (∑ p ∈ D, F p) = ∑ p ∈ D, -F p := by
    refine Finset.sum_nbij' e e he he hinv hinv ?_
    intro p hp
    obtain ⟨h₁,h₂⟩ := hv p hp
    obtain ⟨hw,hf⟩ := (h _ _ h₁ h₂).2.2
    simp only [F,e,hw,hf,mul_neg,neg_neg]
  rw [Finset.sum_neg_distrib] at hsum
  have hz : (∑ p ∈ D, F p) = 0 := by linarith
  rw [two_product_sum]
  change (∑ p ∈ D, F p) / _ / _ = 0
  rw [hz,zero_div,zero_div]

def diffMean (W : Weights A) (X : Config A) (t : Pairs A → ℝ) (g : A → ℝ) :=
  mean W X false (fun π => t π * ∑ x ∈ marks X π, g x) -
    mean W X false t * count W X g

theorem covariance_bound (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    (g : A → ℝ) (t : Pairs A → ℝ) (D : Pairs A → Pairs A → ℝ)
    (R : ℝ) (hzero : two W X (fun π τ =>
      t π * ((∑ x ∈ marks X π, g x) - ∑ y ∈ marks X τ, g y) - D π τ) = 0)
    (hD : ∀ π τ, Valid X π → Valid X τ →
      (D π τ)^2 ≤ R * ∑ x ∈ marks X π,
        let S := component π τ (false,x)
        if Disjoint S B then 0 else (g x - ∑ y ∈ marks X τ ∩ holes S, g y)^2) :
    diffMean W X t g ^ 2 ≤ R * variation W X B g := by
  rw [two_sub,weighted_difference (partition_pos W hw hs ha false),sub_eq_zero] at hzero
  rw [diffMean,count_eq_mean,hzero,variation,← two_mul]
  exact (two_jensen hw hs ha D).trans
    (two_mono_valid hw hs ha fun π hπ τ hτ => hD π τ hπ hτ)

end FromZero.Match
