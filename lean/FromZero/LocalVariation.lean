-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ClusterSwap
public import FromZero.PathMoment
public import FromZero.OutsideMarks
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X B : Config A} {t : Pairs A → ℝ} {K : ℝ}

theorem local_variation (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hb : B ⊆ X) (g : A → ℝ)
    (ht : ∀ π, Valid X π → t π ∈ Set.Icc (0:ℝ) K)
    (hlocal : DependsOn X B t) :
    diffMean W X t g ^ 2 ≤ K^2 * B.card * variation W X B g := by
  let D := fun π τ => t π * (insideMarks X B π τ g - insideMarks X B τ π g)
  apply covariance_bound hw hs ha g t D
  · apply two_antisymm W X (outerSwap B)
    intro π τ hπ hτ
    obtain ⟨hv,hv',he,h₁,_,hw',hi,hm⟩ := outerSwap_law hb hπ hτ W false
    obtain ⟨_,_,he',_,_,_,_,hm'⟩ := outerSwap_law hb hτ hπ W false
    refine ⟨hv,h₁,hw',?_⟩
    have hout (p q : Pairs A) :
        t p * ((∑ x ∈ marks X p, g x) - ∑ x ∈ marks X q, g x) - D p q =
          t p * (outsideMarks X B p q g - outsideMarks X B q p g) := by
      rw [← outside_marks_sub,← outside_marks_sub]
      unfold D insideMarks
      ring
    rw [hout,hout,hlocal _ _ hv hπ hi,outside_marks_swap he hm,outside_marks_swap he' hm']
    ring
  intro π τ hπ hτ
  have ht' := ht π hπ
  unfold D
  rw [mul_pow,mul_assoc (K^2)]
  exact mul_le_mul (pow_le_pow_left₀ ht'.1 ht'.2 2) (inside_sq_le B hπ hτ g)
    (sq_nonneg _) (sq_nonneg _)

end FromZero.Match
