-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedExchange
public import FromZero.MixAffinity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X B : Config A} {W : Weights A} {K : ℝ} {w : Pairs A → ℝ}

lemma start_linear (W : Weights A) (X : Config A)
    (g : Config A → ℝ) (k : ℝ) :
    startMean W X (fun _ S => k*g S) = k * startMean W X (fun _ S => g S) := by
  simp_rw [start_as_mean,seedAvg_mul,mean_pull]

lemma start_sub (W : Weights A) (X : Config A)
    (f g : Config A → ℝ) :
    startMean W X (fun _ S => f S - g S) =
    startMean W X (fun _ S => f S) - startMean W X (fun _ S => g S) := by
  simp_rw [start_as_mean,seedAvg_sub,mean_diff]

lemma start_mono (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    {f g : Pairs A → Config A → ℝ}
    (h : ∀ π, Valid X π → ∀ S ⊆ X, f π S ≤ g π S) :
    startMean W X f ≤ startMean W X g := by
  rw [start_as_mean,start_as_mean]
  exact mean_mono_valid W hw hs ha false fun π hπ => seedAvg_mono hs
    fun _ hP _ hH => h π hπ _ (seedSet_subset hπ hP hH)

lemma tilted_nonnegative (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hr : LocalRatio W X B false K w) (T : Config A) :
    0 ≤ tiltedStart W X w T := by
  rw [← mean_const W (partition_pos W hw hs ha false) 0,tiltedStart]
  exact mean_mono_valid W hw hs ha false fun π hπ =>
    mul_nonneg (hr.2.1 π hπ).1 (seedAvg_prob_nonneg hs X π T)

lemma tilted_total (hr : LocalRatio W X B false K w) :
    ∑ T ∈ X.powerset, tiltedStart W X w T = 1 := by
  simpa only [seedAvg_const,mul_one,hr.1] using tiltedStart_sum W X w (fun _ => 1)

def meetAfter (W : Weights A) (X B : Config A) :=
  started W X (fun _ _ T => ind (¬Disjoint T B))

theorem trim_initial (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed (X ∪ B)) (g : Config A → ℝ) (hg : ∀ T, g T ∈ Set.Icc (0:ℝ) 1) :
    startMean W (X ∪ B) (fun _ S => g (S \ B)) -
      startMean W (X ∪ B) (fun _ S => if S ⊆ X then g S else 0) ≤
        meetAfter W (X ∪ B) B := by
  rw [← start_sub,meetAfter,started]
  refine start_mono hw hs ha fun π _ S hS => ?_
  let P := π.filter fun p => (true,p.2) ∉ S
  have hz := partition_pos W hw hs ha false
  refine le_trans (le_of_eq (mean_const W hz _).symm) ?_
  refine mean_mono_valid W hw hs ha false fun τ _ => ?_
  by_cases h : Disjoint S B
  · have hsub : S ⊆ X := fun u hu =>
      (Finset.mem_union.mp (hS hu)).resolve_right (Finset.disjoint_left.mp h hu)
    rw [ite_eq_left hsub,Finset.sdiff_eq_self_of_disjoint h,sub_self]
    unfold ind
    split <;> simp
  have hn : ¬Disjoint (grow S ∅ P τ) B := fun he => h (he.mono_left Finset.subset_union_left)
  have he : ind (¬Disjoint (grow S ∅ P τ) B) = 1 := by simp [ind,hn]
  refine le_trans ?_ he.symm.le
  exact (sub_le_self _ (by split; exact (hg S).1; exact le_rfl)).trans (hg _).2

end FromZero.Match
