-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MarkSum
public import FromZero.ActiveMove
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
    {u : Defect A} {z : A} {κ C K : ℝ}

/-- For a fixed support, the geometric oscillation and the contribution
of the open paths are accounted for separately. -/
def motionCost (W : Weights A) (X : Config A) (Q : Finset A) (δ : ℝ) :=
  δ^2 * markSum W X Q + activeSum W X (onSites Q)

def onSupport (Q : Finset A) (g : A → ℝ) (δ : ℝ) :=
  ∀ x ∈ Q, ∀ y ∈ Q, |g x - g y| ≤ δ

lemma motionCost_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (Q : Finset A) (δ : ℝ) :
    0 ≤ motionCost W X Q δ :=
  add_nonneg (mul_nonneg (sq_nonneg _) (sum_mark_unit hw hs ha Q).1)
    (activeSum_nonneg hw hs ha _)

lemma motionCost_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (Q : Finset A) {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    motionCost W X Q δ ≤ 3 * (Q.card : ℝ) := by
  have h₁ := (mul_le_of_le_one_left (sum_mark_unit hw hs ha Q).1
    (pow_le_one₀ hδ.1 hδ.2 (n := 2))).trans (sum_mark_unit hw hs ha Q).2
  have h₂ := (active_le_meet hw hs ha (onSites Q)).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (meet_le_one hw hs ha _))
  have he : (onSites Q).card = 2 * Q.card := by simp [onSites]
  rw [he,Nat.cast_mul,Nat.cast_ofNat] at h₂
  unfold motionCost
  linarith only [h₁,h₂]

def MotionComparison (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (K : ℝ) :=
  ∀ Q B X Y j f, Tracks Q B dist r X Y j f → allowed X →
    ∀ δ, Comparable (K^j) (motionCost W X Q δ) (motionCost W Y Q δ)

theorem uniform_motion (d : Dim) (r : ℕ) {C₁ : ℝ} (hc : 0 < C₁) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
    s.good d.toNat r (distance (d := d)) C₁ κ →
      MotionComparison (law (d := d) s) (distance (d := d)) r K := by
  obtain ⟨H,hH,hA⟩ := active_move d r hc
  let K := max H (moveConst d r ^ 2)
  refine ⟨K,hH.trans (le_max_left _ _),?_⟩
  intro L inst s κ hs Q B X Y j f hf ha δ
  have hw := Clean.kernel_w (d := d) s
  have hb := hf.allowed_iff.mpr ha
  have h₁ := Comparable.mono (pow_le_pow_left₀ (sq_nonneg _) (le_max_right H _) j)
    (sum_mark_unit hw hs.1 ha Q).1 (sum_mark_unit hw hs.1 hb Q).1 (hf.marks hs.1 ha)
  have h₂ := Comparable.mono (pow_le_pow_left₀ (zero_le_one.trans hH)
    (le_max_left H (moveConst d r ^ 2)) j)
    (activeSum_nonneg hw hs.1 ha _) (activeSum_nonneg hw hs.1 hb _)
    (hA L s κ hs Q B X Y j f hf ha)
  unfold Comparable motionCost
  rw [mul_add (K^j),mul_add (K^j),mul_left_comm (K^j) (δ^2),
    mul_left_comm (K^j) (δ^2)]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h₁.1 (sq_nonneg _)) h₂.1,
    add_le_add (mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg _)) h₂.2⟩

end FromZero.Match
