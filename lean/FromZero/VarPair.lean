-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PairCut
public import FromZero.LeafTarget
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

private lemma pairCut_vary {x u : V d L} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hxu : 0 ≤ distance (d := d) x u)
    (hl : b ≤ a + distance (d := d) x u) (y : V d L) :
    (pairCut d L a).pair x y ≤
      (1 + distance (d := d) x u)^(d.toNat+1) * (pairCut d L b).pair x y := by
  have hxy := distance_nonneg (d := d) x y
  have h₁ : 1 ≤ 1 + distance (d := d) x u := le_add_of_nonneg_right hxu
  dsimp only [pairCut]
  rw [mul_left_comm ((1 + distance (d := d) x u)^_),mul_min_of_nonneg _ _ (pow_nonneg (zero_le_one.trans h₁) (d.toNat+1)),
    mul_one,← mul_pow]
  refine mul_le_mul_of_nonneg_left (min_le_min (one_le_pow₀ h₁) ?_) (by norm_num)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (1 + distance (d := d) x u),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hl,mul_nonneg ha hxu]

theorem variable_pair_bound {t : V d L → ℝ} (ht : ∀ x, 0 ≤ t x)
    (hl : ∀ x y, t x ≤ t y + distance (d := d) x y) (x y u v : V d L) :
    (pairCut d L (t u)).pair u v ≤
      (1 + distance (d := d) x u) ^ (2*d.toNat+2) *
      (1 + distance (d := d) y v) ^ (2*d.toNat+2) *
      (pairCut d L (t x)).pair x y := by
  have hX := distance_nonneg (d := d) x u
  have hY := distance_nonneg (d := d) y v
  have h₁ : 1 ≤ 1 + distance (d := d) x u := le_add_of_nonneg_right hX
  have h₂ : 1 ≤ 1 + distance (d := d) y v := le_add_of_nonneg_right hY
  have h₃ := pairCut_vary (ht u) (ht x) hX (hl x u) y
  refine (pairCut_pair_le (d := d) (ht u) x y u v).trans ?_
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity :
    0 ≤ (1 + distance (d := d) x u) ^ (d.toNat + 1) *
      (1 + distance (d := d) y v) ^ (d.toNat + 1))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (((pairCut_bounded (d := d) (L := L) (ht x)).2 x y).1)
  rw [mul_right_comm,← pow_add,show d.toNat+1+(d.toNat+1)=2*d.toNat+2 by omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂ (by omega)) (by positivity)

theorem variable_pair_base {t : V d L → ℝ} (ht : ∀ x, 0 ≤ t x)
    (hl : ∀ x y, t x ≤ t y + distance (d := d) x y) (x y : V d L) :
    (pairCut d L (t y)).base y ≤ (pairCut d L (t x)).pair x y := by
  have hxy := distance_nonneg (d := d) x y
  have hx := ht x
  have hy := ht y
  rw [pairCut_base hy]
  unfold pairCut
  dsimp only
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by norm_num)
  · exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right hy))
  refine pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_) _
  linarith only [hl x y,mul_nonneg hy hxy]

end FromZero.Leaf
