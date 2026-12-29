-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FocusSwap
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {Y B : Config A}
    {W : Weights A} {t : Bool} {K : ℝ} {w : Pairs A → ℝ}

/-- A normalized change of the matching measure supported at B.
Part of B may already have been deleted. -/
def LocalRatio (W : Weights A) (Y B : Config A) (t : Bool) (K : ℝ) (w : Pairs A → ℝ) :=
  mean W Y t w = 1 ∧ (∀ π, Valid Y π → w π ∈ Set.Icc (0:ℝ) K) ∧
    DependsOn Y (B ∩ Y) w

lemma mean_pull (W : Weights A) (X : Config A) (t : Bool) (f : Pairs A → ℝ) (c : ℝ) :
    mean W X t (fun p => c * f p) = c * mean W X t f := by
  rw [mean,mean,← mul_div_assoc,Finset.mul_sum]
  exact congrArg (· / partition W X t) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

lemma mean_push (W : Weights A) (X : Config A) (t : Bool) (f : Pairs A → ℝ) (c : ℝ) :
    mean W X t (fun p => f p * c) = mean W X t f * c := by
  simp only [mean,← mul_assoc,← Finset.sum_mul,div_mul_eq_mul_div]

lemma mean_diff (W : Weights A) (X : Config A) (t : Bool) (f g : Pairs A → ℝ) :
    mean W X t (fun p => f p - g p) = mean W X t f - mean W X t g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib,sub_div]

lemma mean_plus (W : Weights A) (X : Config A) (t : Bool) (f g : Pairs A → ℝ) :
    mean W X t (fun p => f p + g p) = mean W X t f + mean W X t g := by
  simp only [mean,mul_add,Finset.sum_add_distrib,add_div]

/-- Exchange bound. The witness cost H need only dominate one
when both the local ratio and the observed growth change. -/
theorem local_ratio_loss (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed Y) (hr : LocalRatio W Y B t K w)
    (g : Pairs A → ℝ) (hg : ∀ π, Valid Y π → |g π| ≤ 1)
    (H : Pairs A → Pairs A → ℝ)
    (hh : ∀ π ρ, Valid Y π → Valid Y ρ → 0 ≤ H π ρ)
    (he : ∀ π ρ, Valid Y π → Valid Y ρ → w π ≠ w ρ →
      g π ≠ g (focus (B ∩ Y) π ρ) → 1 ≤ H π ρ) :
    mean W Y t (fun π => (1-w π)*g π) ≤ K * mean W Y t (fun π => mean W Y t (H π)) := by
  let f := fun π ρ => (w ρ - w π) * g π
  let e := focus (B ∩ Y)
  have hz := partition_pos W hw hs ha t
  have heq : mean W Y t (fun π => (1-w π)*g π) =
      mean W Y t (fun π => mean W Y t (f π)) := by
    simp only [f,mean_push,mean_diff,mean_const W hz,hr.1]
  have he' := focus_mean W t (show B ∩ Y ⊆ Y from Finset.inter_subset_right) f
  have hpt : ∀ π ρ, Valid Y π → Valid Y ρ →
      f π ρ + f (e π ρ) (e ρ π) ≤ 2*K * H π ρ := by
    intro π ρ hπ hρ
    obtain ⟨h₁,h₂,_,_,_,h₃,_⟩ := focus_law W t (B := B ∩ Y)
      Finset.inter_subset_right hπ hρ
    have h₄ := (focus_law W t (B := B ∩ Y) Finset.inter_subset_right hρ hπ).2.2.2.2.2.1
    have h₅ : w (e π ρ) = w ρ := hr.2.2 _ _ h₁ hρ h₃
    have h₆ : w (e ρ π) = w π := hr.2.2 _ _ h₂ hπ h₄
    have h₇ := hr.2.1 π hπ
    have h₈ := hr.2.1 ρ hρ
    have hk : 0 ≤ K := h₇.1.trans h₇.2
    have hp := mul_nonneg (show 0 ≤ 2*K by positivity) (hh _ _ hπ hρ)
    unfold f
    rw [h₅,h₆]
    by_cases h : w π = w ρ
    · simpa [h] using hp
    by_cases h' : g π = g (e π ρ)
    · rw [h']
      linarith only [hp]
    have hw' : |w ρ - w π| ≤ K := abs_le.mpr
      ⟨by linarith only [h₇.2,h₈.1],by linarith only [h₇.1,h₈.2]⟩
    have hg' : |g π - g (e π ρ)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [hg π hπ,hg _ h₁])
    calc
      _ = (w ρ-w π)*(g π-g (e π ρ)) := by ring
      _ ≤ |(w ρ-w π)*(g π-g (e π ρ))| := le_abs_self _
      _ ≤ K*2 := by rw [abs_mul]; exact mul_le_mul hw' hg' (abs_nonneg _) hk
      _ ≤ _ := by rw [mul_comm K]; exact le_mul_of_one_le_right (by positivity) (he _ _ hπ hρ h h')
  have hmean := mean_mono_valid W hw hs ha t
    (f := fun π => mean W Y t (fun ρ => f π ρ + f (e π ρ) (e ρ π)))
    (g := fun π => mean W Y t (fun ρ => 2*K*H π ρ))
    (fun π hπ => mean_mono_valid W hw hs ha t (fun ρ hρ => hpt π ρ hπ hρ))
  simp_rw [mean_plus,mean_pull] at hmean
  rw [heq]
  unfold e at hmean
  linarith only [he',hmean]

end FromZero.Match
