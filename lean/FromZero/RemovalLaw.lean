-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StopLaw
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X : Config A} {W : Weights A} {R : Rule A}

lemma horizon_const (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (j : ℕ) {c : ℝ} {g : Config A → ℝ} (hg : ∀ S ⊆ X, g S = c) :
    future W X g j R = c := by
  induction j generalizing R with
  | zero => exact hg _ hr.2.1
  | succ j ih =>
    rw [future]
    refine Eq.trans ?_ (step_const hw hs hr c)
    unfold stepMean
    refine mean_congr_valid W _ _ fun π hπ => mean_congr_valid W _ _ fun τ hτ => ?_
    have hv := (grow_properties hr hπ hτ).2.2.2.2
    simp only [ih (hv true),ih (hv false)]
    ring

lemma exitProb_const (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    {c : ℝ} {g : Config A → ℝ} (hg : ∀ S ⊆ X, g S = c) :
    (∑ T : Config A, exitProb W X T * g T) = c := by
  rw [exitProb_mean hw hs ha]
  have h (j : ℕ) : startMean W X (fun _ S => future W X g j (firstRule S)) = c := by
    refine Eq.trans ?_ (startMean_const W (partition_pos W hw hs ha false) c)
    apply le_antisymm
    · exact start_rule_mono hw hs ha fun _ hr => (horizon_const hw hs hr j hg).le
    exact start_rule_mono hw hs ha fun _ hr => (horizon_const hw hs hr j hg).ge
  simp_rw [h,tsum_mul_right,stopped_weights_hasSum.tsum_eq,one_mul]

lemma exitProb_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X) :
    ∑ T, exitProb W X T = 1 := by
  simpa only [mul_one] using exitProb_const hw hs ha (c := 1)
    (g := fun _ => 1) (fun _ _ => rfl)

lemma exitProb_supported (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    {T : Config A} (hT : ¬ T ⊆ X) : exitProb W X T = 0 := by
  have h (S : Config A) (hS : S ⊆ X) : ind (S = T) = 0 := by
    have hn : S ≠ T := fun he => hT (he ▸ hS)
    simp [ind,hn]
  simpa [ind] using exitProb_const hw hs ha h

def removeProb (W : Weights A) (X : Config A) (S : Finset A) :=
  ∑ T : Config A, if doubles T = S then exitProb W X T else 0

lemma removeProb_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    (S : Finset A) : 0 ≤ removeProb W X S := by
  refine Finset.sum_nonneg fun T _ => ?_
  split
  · exact exitProb_nonneg hw hs ha T
  exact le_rfl

lemma removeProb_supported (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X)
    {S : Finset A} (hn : ¬ S ⊆ doubles X) : removeProb W X S = 0 := by
  refine Finset.sum_eq_zero fun T _ => ?_
  split
  next he =>
    apply exitProb_supported hw hs ha
    intro ht
    apply hn
    rw [← he]
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht (Finset.mem_filter.mp hx).2⟩
  exact rfl

theorem removeProb_dot (W : Weights A) (X : Config A) (f : Finset A → ℝ) :
    (∑ S, removeProb W X S * f S) = ∑ T, exitProb W X T * f (doubles T) := by
  simp only [removeProb,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp

theorem removeProb_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X) :
    ∑ S, removeProb W X S = 1 := by
  simpa only [mul_one,exitProb_total hw hs ha] using removeProb_dot W X (fun _ => 1)

theorem removeProb_size (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X) :
    (∑ S, removeProb W X S * S.card) = stopped W X :=
  (removeProb_dot W X (fun S => S.card)).trans (exitProb_doubles hw hs ha)

end FromZero.Match
