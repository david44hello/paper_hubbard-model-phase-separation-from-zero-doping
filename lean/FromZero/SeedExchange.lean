-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedMeasure
public import FromZero.LocalCovariance
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X B : Config A}
    {W : Weights A} {K : ℝ} {q : Bool} {w : Pairs A → ℝ}

def dropMean (W : Weights A) (X B : Config A) (g : Config A → ℝ)
    (π ρ : Pairs A) :=
  seedAvg W X π (fun S => g (S \ grow (B ∩ X) ∅ π ρ))

theorem dropped_cancellation (hr : LocalRatio W X B false K w) (g : Config A → ℝ)
    (hres : ∀ π ρ, Valid X π → Valid X ρ →
      dropMean W X B g (focus (B ∩ X) π ρ) (focus (B ∩ X) ρ π) = dropMean W X B g π ρ) :
    two W X (fun π ρ => (w ρ - w π) * dropMean W X B g π ρ) = 0 := by
  apply two_antisymm W X (focus (B ∩ X))
  intro π ρ hπ hρ
  obtain ⟨hp,hq,h₁,_,hw',hi,_⟩ := focus_law W false (B := B ∩ X)
    Finset.inter_subset_right hπ hρ
  have hj := (focus_law W false (B := B ∩ X) Finset.inter_subset_right hρ hπ).2.2.2.2.2.1
  refine ⟨hp,h₁,hw',?_⟩
  rw [hr.2.2 _ _ hp hρ hi,hr.2.2 _ _ hq hπ hj,hres _ _ hπ hρ]
  ring

lemma seed_expect_signal (W : Weights A) (X B : Config A) (q : Bool) :
    two W X (fun π ρ =>
      seedAvg W X π (fun S => ind (seedSignal B q π ρ (firstSet π ρ S)))) =
    started W X (fun π ρ T => ind (seedSignal B q π ρ T)) := by
  rw [two,started,start_as_mean]
  simp_rw [mean_seedAvg]
  rfl

theorem seed_ratio_bound (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hr : LocalRatio W X B false K w) (hd : detects X B q w)
    (g : Config A → ℝ) (hg : ∀ S, |g S| ≤ 1)
    (hres : ∀ π ρ, Valid X π → Valid X ρ →
      dropMean W X B g (focus (B ∩ X) π ρ) (focus (B ∩ X) ρ π) = dropMean W X B g π ρ) :
    startMean W X (fun _ S => g S) - mean W X false (fun π => w π * seedAvg W X π g) ≤
      2*K * started W X (fun π ρ T => ind (seedSignal B q π ρ T)) := by
  have hz := partition_pos W hw hs ha false
  have he :
      startMean W X (fun _ S => g S) - mean W X false (fun π => w π * seedAvg W X π g) =
      two W X (fun π ρ => (w ρ - w π) * seedAvg W X π g) := by
    simp only [two,start_as_mean,mean_push,mean_diff,mean_const W hz,hr.1,sub_mul,one_mul]
  rw [he,← seed_expect_signal,← two_mul]
  conv_lhs => rw [← sub_zero (two W X _),← dropped_cancellation hr g hres,← two_sub]
  refine two_mono_valid hw hs ha fun π hπ ρ hρ => ?_
  rw [← mul_sub,dropMean,← seedAvg_sub,← seedAvg_mul,← seedAvg_mul]
  refine seedAvg_mono hs fun P hp H _ => ?_
  let S := seedSet P H
  let T := grow (B ∩ X) ∅ π ρ
  have h₁ := hr.2.1 _ hπ
  have h₂ := hr.2.1 _ hρ
  have hk := h₁.1.trans h₁.2
  have hi (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp
  have hnn := mul_nonneg (show 0 ≤ 2*K by positivity)
    (hi (seedSignal B q π ρ (firstSet π ρ S)))
  by_cases hn : w π = w ρ
  · simpa only [hn,sub_self,zero_mul] using hnn
  by_cases ht : Disjoint T S
  · rw [Finset.sdiff_eq_self_of_disjoint ht.symm,sub_self,mul_zero]
    exact hnn
  have hh := detected_start hπ hρ hp hd hn ht
  rw [show ind (seedSignal B q π ρ (firstSet π ρ S)) = 1 from by simp [ind,S,hh],mul_one]
  have h₃ : |w ρ - w π| ≤ K := abs_le.mpr
    ⟨by linarith only [h₁.2,h₂.1],by linarith only [h₂.2,h₁.1]⟩
  have h₄ : |g S - g (S \ T)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith only [hg S,hg (S \ T)])
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm (2:ℝ)]
  exact mul_le_mul h₃ h₄ (abs_nonneg _) hk

end FromZero.Match
