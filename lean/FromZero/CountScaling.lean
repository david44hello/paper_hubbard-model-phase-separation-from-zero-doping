-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalCovariance
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X B : Config A} {π τ β : Pairs A} {K C : ℝ}

lemma variation_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (B : Config A) (g : A → ℝ) :
    0 ≤ variation W X B g := by
  have hz := partition_pos W hw hs ha false
  have he : two W X (fun _ _ => 0) = 0 := by simp_rw [two,mean_const W hz]
  rw [← he,variation]
  refine two_mono_valid hw hs ha fun π _ τ _ => Finset.sum_nonneg fun x _ => ?_
  dsimp only
  split
  · exact le_rfl
  exact sq_nonneg _

lemma scale_square {K p : ℝ} (h : 1 ≤ K * p) (x : ℝ) :
    x^2 ≤ K^2 * (p*x)^2 := by
  rw [mul_pow,← mul_assoc,← mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h)

lemma add_count_bound (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) {r : ℕ} {dist : A → A → ℝ} (hb : addition dist r X B)
    (hv : Valid B β) (hc : 0 < C) (hk : C^2 * (2*r) ≤ K)
    (hp : 1/C ≤ mean W (X ∪ B) false (fun π => ind (β ⊆ π)))
    (g : A → ℝ)
    (hcov : diffMean W (X ∪ B) (fun π => ind (β ⊆ π)) g ^ 2 ≤
      B.card * variation W (X ∪ B) B g) :
    (count W (X ∪ B) g - count W X g)^2 ≤ K * variation W (X ∪ B) B g := by
  have h₁ := (div_le_iff₀' hc).mp hp
  have hpos := variation_nonneg hw hs (allowed_union ha hb.1 hb.2.2.1) B g
  rw [diffMean,add_density hw hs ha hb.1 hb.2.2.1 hv,← mul_sub] at hcov
  rw [sub_sq_comm]
  refine (scale_square h₁ _).trans ((mul_le_mul_of_nonneg_left hcov (sq_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (size_addition hb) (sq_nonneg C)).trans hk) hpos

lemma move_count_bound (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (u : Defect A) (z : A)
    (hk : 2*C^2 ≤ K) (hk' : 2*C^4 ≤ K)
    (g : A → ℝ) (t : Pairs A → ℝ)
    (hp : 1 ≤ C * mean W X false t)
    (ht : mean W X false t * count W (X.image (move u z)) g =
        mean W X false (fun π => t π * ∑ x ∈ marks X π, g x) +
        (if u.1 then 0 else (g z - g u.2) * markProb W X u.2))
    (hcov : diffMean W X t g ^ 2 ≤ C^2 * variation W X {u} g) :
    (count W (X.image (move u z)) g - count W X g)^2 ≤
        (if u.1 then 0 else K*(g z - g u.2)^2 * markProb W X u.2 ^ 2) +
        K * variation W X {u} g := by
  let e := if u.1 then 0 else (g z - g u.2) * markProb W X u.2
  have he : mean W X false t * (count W (X.image (move u z)) g - count W X g) =
      e + diffMean W X t g := by
    rw [mul_sub,ht,diffMean]
    dsimp only [e]
    ring
  refine (scale_square hp _).trans ?_
  rw [he]
  have h₁ : (e + diffMean W X t g)^2 ≤ 2*e^2 + 2*diffMean W X t g ^ 2 := by
    linarith only [sq_nonneg (e - diffMean W X t g)]
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)).trans ?_
  rw [mul_add]
  apply add_le_add
  · unfold e
    split
    · simp
    rw [mul_pow,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_comm _ _).le.trans hk) (sq_nonneg _)) (sq_nonneg _)
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hcov (by positivity)).trans ?_
    rw [← mul_assoc,show C^2 * 2 * C^2 = 2*C^4 by ring]
    exact mul_le_mul_of_nonneg_right hk' (variation_nonneg hw hs ha _ _)

end FromZero.Match
