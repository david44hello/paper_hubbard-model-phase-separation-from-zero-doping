-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CountMotion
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
    {u : Defect A} {z : A} {κ C K : ℝ} {g : A → ℝ} {δ H : ℝ}

theorem Tracks.count_both (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hc : 0 < C) (hl : ∀ T, allowed T → CountBound W dist r C T)
    (hk : 1 ≤ K) (ht : MotionComparison W dist r K)
    (hf : Tracks Q B dist r X Y j f) (hj : j ≤ 2*r)
    (ha : allowed X) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, g x ≤ 4 * W.seed.single x) (hδ : onSupport Q g δ) :
    let d := (count W Y g - count W X g)^2
    d ≤ routeFactor K (8*C) r * motionCost W X Q δ ∧
      d ≤ routeFactor K (8*C) r * motionCost W Y Q δ := by
  have h := hf.count_left hw hs hc hl hk ht ha hg hp hδ
  obtain ⟨h₁,_,h₃⟩ := route_coeff hk (by positivity : 0 < 8*C) hj
  refine ⟨h.trans (mul_le_mul_of_nonneg_right h₁ (motionCost_nonneg hw hs ha Q δ)),?_⟩
  have he := (ht _ _ _ _ _ _ hf ha δ).1
  refine h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃ (motionCost_nonneg hw hs (hf.allowed_iff.mpr ha) Q δ)

lemma count_add_source (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hc : 0 < C) (hl : CountBound W dist r C X)
    (ha : allowed X) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, g x ≤ 4 * W.seed.single x)
    (hb : addition dist r X B) :
    (count W (X ∪ B) g - count W X g)^2 ≤ 8*C * activeSum W (X ∪ B) B := by
  have h₁ := variation_active hw hs (allowed_union ha hb.1 hb.2.2.1) hg hp B
  rw [mul_comm (8:ℝ),mul_assoc]
  exact ((hl g hg).2 B hb).trans (mul_le_mul_of_nonneg_left h₁ hc.le)

def countFactor (K C H : ℝ) (r : ℕ) :=
  4 * routeFactor K (8*C) r + 2 * (8*C * ((2*r : ℝ) * H^(2*r)))

lemma countFactor_pos (hk : 1 ≤ K) (hc : 0 < C) (hh : 1 ≤ H) (r : ℕ) :
    0 < countFactor K C H r := by unfold countFactor routeFactor; positivity

private lemma split_count {x y z P T m a : ℝ} (hp : 0 ≤ P) (ht : 0 ≤ T)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (h₁ : (x-z)^2 ≤ P*m) (h₂ : (z-y)^2 ≤ T*a) :
    (x-y)^2 ≤ (2*P+2*T)*(m+a) := by
  linarith only [sq_nonneg (x+y-2*z),h₁,h₂,mul_nonneg hp ha,mul_nonneg ht hm]

theorem Tracks.count_added (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hd : ∀ a b, dist a b = dist b a)
    (hc : 0 < C) (hl : ∀ T, allowed T → CountBound W dist r C T)
    (hk : 1 ≤ K) (ht : MotionComparison W dist r K)
    (hh : 1 ≤ H) (hm : Transfers W dist r κ H)
    (hf : Tracks Q B dist r X Y j f) (hj : j ≤ 2*r)
    (ha : allowed X) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, g x ≤ 4 * W.seed.single x) (hδ : onSupport Q g δ)
    (hb : addition dist r X B) (hy : Disjoint Y B) (hq : ∀ u ∈ B, u.2 ∈ Q) :
    let d := (count W (Y ∪ B) g - count W X g)^2
    d ≤ countFactor K C H r * (motionCost W X Q δ + meetAfter W (X ∪ B) B) ∧
      d ≤ countFactor K C H r * motionCost W (Y ∪ B) Q δ := by
  intro d
  have hY := hf.allowed_iff.mpr ha
  have hA := allowed_union ha hb.1 hb.2.2.1
  have hE := allowed_union hY hy hb.2.2.1
  have h₁ := (hf.count_both hw hs hc hl hk ht hj ha hg hp hδ).1
  have h₂ := (hf.enlarge.count_both hw hs hc hl hk ht hj hA hg hp hδ).2
  have h₃ := count_add_source hw hs hc (hl X ha) ha hg hp hb
  have h₄ := count_add_source hw hs hc (hl Y hY) hY hg hp (Tracks.addition_end hb hy)
  have hhit : meetAfter W (Y ∪ B) B ≤ H^(2*r) * meetAfter W (X ∪ B) B :=
    ((hf.enlarge.costs (I := none) hd hh hm hA trivial).2.2).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh hj) (meetAfter_nonnegative hw hs hA B))
  have h₅ : 0 ≤ routeFactor K (8*C) r := by unfold routeFactor; positivity
  have h₆ : 0 ≤ 8*C * (2*r * H^(2*r)) := by positivity
  constructor
  · have hreduce : 2 * routeFactor K (8*C) r + 2 * (8*C*(2*r*H^(2*r))) ≤ countFactor K C H r := by
      unfold countFactor; linarith only [h₅]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hreduce (add_nonneg (motionCost_nonneg hw hs ha _ _) (meetAfter_nonnegative hw hs hA B)))
    rw [show d = (count W X g - count W (Y ∪ B) g)^2 from sub_sq_comm _ _]
    refine split_count h₅ h₆ (motionCost_nonneg hw hs ha _ _)
      (meetAfter_nonnegative hw hs hA B) (z := count W Y g) (by rw [sub_sq_comm]; exact h₁) ?_
    rw [sub_sq_comm,mul_assoc (8*C),mul_assoc (2*(r:ℝ))]
    refine h₄.trans (mul_le_mul_of_nonneg_left ((active_le_meet hw hs hE B).trans ?_) (by positivity))
    exact mul_le_mul (size_addition hb) hhit (meetAfter_nonnegative hw hs hE B) (by positivity)
  have hm' := (ht _ _ _ _ _ _ hf.enlarge hA δ).1
  have hB : B ⊆ onSites Q := fun v hv => mem_onSites.mpr (hq v hv)
  have hsa : activeSum W (X ∪ B) B ≤ motionCost W (X ∪ B) Q δ :=
    le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (sum_mark_unit hw hs hA Q).1)
      (Finset.sum_le_sum_of_subset_of_nonneg hB (fun v _ _ => (charge_positive hw hs hA v).1))
  have h₇ := h₃.trans (mul_le_mul_of_nonneg_left (hsa.trans hm') (by positivity))
  rw [← mul_assoc] at h₇
  have h₈ := h₇.trans (mul_le_mul_of_nonneg_right
    (route_coeff hk (by positivity : 0 < 8*C) hj).2.1 (motionCost_nonneg hw hs hE _ _))
  have h₉ := mul_nonneg h₆ (motionCost_nonneg hw hs hE Q δ)
  unfold d countFactor
  linarith only [h₂,h₈,h₉,sq_nonneg (count W (Y ∪ B) g + count W X g -
    2 * count W (X ∪ B) g)]

end FromZero.Match
