-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MotionCost
public import FromZero.ActiveVariance
public import FromZero.ActivePath
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ} {g : A → ℝ} {δ : ℝ}

lemma variation_active (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, g x ≤ 4 * W.seed.single x) (B : Config A) :
    variation W X B g ≤ 8 * activeSum W X B := by
  refine (variation_le_singletons hw hs ha g B).trans ?_
  rw [activeSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => (variation_le_pathWeight hw hs ha g hg hp u).trans
    (mul_le_mul_of_nonneg_left (pathWeight_le_startActive hw hs ha u) (by norm_num))

lemma count_move (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hc : 0 < C) (hl : CountBound W dist r C X)
    (ha : allowed X) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, g x ≤ 4 * W.seed.single x) (hδ : onSupport Q g δ)
    (hu : u.2 ∈ Q) (hz : z ∈ Q) (hm : nearMove dist r X u z) :
    (count W (X.image (move u z)) g - count W X g)^2 ≤
      8*C * motionCost W X Q δ := by
  refine ((hl g hg).1 _ _ hm).trans ?_
  rw [motionCost,mul_add (8*C)]
  apply add_le_add
  · have hn := (sum_mark_unit hw hs ha Q).1
    split
    · positivity
    rw [mul_assoc C]
    have hx := mark_unit hw hs ha u.2
    have h₁ : markProb W X u.2 ^ 2 ≤ markSum W X Q :=
      (show markProb W X u.2 ^ 2 ≤ markProb W X u.2 by
        rw [sq]; exact mul_le_of_le_one_right hx.1 hx.2).trans (Finset.single_le_sum
        (fun x _ => (mark_unit hw hs ha x).1) hu)
    have h₂ : (g z - g u.2)^2 ≤ δ^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hδ _ hz _ hu) 2
    exact mul_le_mul (by linarith only [hc]) (mul_le_mul h₂ h₁ (sq_nonneg _) (sq_nonneg _))
      (by positivity) (by positivity)
  have h₁ := variation_active hw hs ha hg hp {u}
  have h₂ : activeSum W X {u} ≤ activeSum W X (onSites Q) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr (mem_onSites.mpr hu))
      (fun v _ _ => (charge_positive hw hs ha v).1)
  rw [mul_comm (8:ℝ) C,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))) hc.le

theorem Tracks.count_left (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hc : 0 < C) (hl : ∀ T, allowed T → CountBound W dist r C T)
    (hk : 1 ≤ K) (ht : MotionComparison W dist r K)
    (hf : Tracks Q B dist r X Y j f)
    (ha : allowed X) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, g x ≤ 4 * W.seed.single x) (hδ : onSupport Q g δ) :
    (count W Y g - count W X g)^2 ≤ (4*K)^j*(8*C)*motionCost W X Q δ := by
  induction hf with
  | refl =>
    rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (motionCost_nonneg hw hs ha _ _)
  | @step X Y j f u z hu hz hm hv ht' hf ih =>
    have hm' := Tracks.step (B := B) u z hu hz hm hv ht' (.refl _)
    have he := (ht _ _ _ _ _ _ hm' ha δ).2
    rw [pow_one] at he
    apply le_trans _ (route_induction_step (by positivity : 0 < 8*C) hk
      (motionCost_nonneg hw hs ha Q δ) he
      (count_move hw hs hc (hl X ha) ha hg hp hδ hu hz hm)
      (ih ((allowed_image_move u z).mpr ha)))
    linarith only [sq_nonneg (count W Y g + count W X g - 2*count W (X.image (move u z)) g)]

end FromZero.Match
