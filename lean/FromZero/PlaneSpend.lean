-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneAllowance
public import FromZero.HighPhysical
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Leaf
variable {s T R H C a e δ μ U : ℝ} {M l : ℕ}
open Coherent.PlanarCost (planeBulk planeChange)
open ExactHubbard.Layout (weightFactor weightFactor_pos)

lemma plane_change_pos : 0 < planeChange := by unfold planeChange; norm_num

def squareCap (M : ℕ) (T : ℝ) :=
  1 + planeRegion M T + bandCost .d2 M T / rhoStarConst .d2

lemma square_cap_one (M : ℕ) (ht : 0 ≤ T) : 1 ≤ squareCap M T :=
  (le_add_of_nonneg_right (plane_region_nn M T)).trans
    (le_add_of_nonneg_right (div_nonneg (band_nn .d2 M ht) (Sec1.rhoStarConst_pos .d2).le))

lemma plane_factor_le (M : ℕ) (hs : 1 ≤ s) (ht : s ≤ T) :
    planeRegion M s ≤ planeRegion M T := by
  have := zero_le_one.trans hs
  unfold planeRegion Contours.thickFactor
  gcongr

lemma square_region_le (M : ℕ) (hs : 1 ≤ s) (ht : s ≤ T) :
    squareRate M s ≤ squareCap M T := by
  have hρ := Sec1.rhoStarConst_pos .d2
  have hv := zero_le_one.trans hs
  exact add_le_add ((plane_factor_le M hs ht).trans (le_add_of_nonneg_left zero_le_one))
    ((div_le_div_of_nonneg_right (band_mono .d2 M hv ht) (by positivity)).trans
      (div_le_div_of_nonneg_left (band_nn .d2 M (hv.trans ht)) hρ
        (le_mul_of_one_le_right hρ.le (one_le_pow₀ hs))))

lemma turn_square (hs : 1 ≤ s)
    (hA : planeChange * planeWall M ≤ a/2 * s)
    (hK : 2 * planeChange * |H| ≤ s) :
    0 ≤ (planeChange/s^2) ∧ (planeChange/s^2) ≤ planeChange ∧
    (planeChange/s^2) * (planeWall M * s^2) ≤ a/2 * s ∧
    (planeChange/s^2) * H ≤ 1/2 := by
  have ht := plane_change_pos
  have hs' := zero_lt_one.trans_le hs
  refine ⟨by positivity,div_le_self ht.le (one_le_pow₀ hs),?_,?_⟩
  · rw [show planeChange / s^2 * (planeWall M * s^2) = planeChange * planeWall M by field_simp]
    exact hA
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hK,mul_le_mul_of_nonneg_left (le_abs_self H) ht.le,
    mul_le_mul_of_nonneg_left hs hs'.le]

lemma square_majorant {P : ℝ} (hs : 1 ≤ s) (ht : s ≤ T)
    (hu : 0 < U) (hr : 1 ≤ R) (ha : 0 < a) (he : 0 < e)
    (hp : 0 ≤ P) (hp' : P ≤ 1) (hpA : P * squareCap M T ≤ a/2)
    (hA : planeChange * planeWall M ≤ a/2 * s)
    (hK : 2 * planeChange * |H| ≤ s)
    (hR : 1584 * planeRegion M T ≤ a * R)
    (hpair : 4 / rhoStarConst .d2 + planeChange * 112 ≤ e * U)
    (hpath : 2*T^4 / rhoStarConst .d2 + planeChange * (2*T^4) ≤ e * U) :
    SquareSpend M s U R P ((planeChange/s^2)) H a e := by
  have ht' := (zero_lt_one.trans_le hs).trans_le ht
  have hv := zero_lt_one.trans_le hs
  have hρ := Sec1.rhoStarConst_pos .d2
  have hρ' := le_mul_of_one_le_right hρ.le (one_le_pow₀ (n := 2) hs)
  have hU := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le (one_le_pow₀ (n := 2) hr)) he.le
  obtain ⟨hQ,hQ',harea,hkin⟩ := turn_square hs hA hK
  refine ⟨hp,hQ,(div_le_iff₀ (zero_lt_one.trans_le hr)).mpr
    ((mul_le_mul_of_nonneg_left (plane_factor_le M hs ht) (by norm_num)).trans hR),?_,?_,?_,hkin⟩
  · have hbulk := (mul_le_mul_of_nonneg_left (square_region_le M hs ht) hp).trans hpA
    have hbulk' := hbulk.trans (le_mul_of_one_le_right (by positivity) hs)
    linarith only [harea,hbulk']
  · refine le_trans ?_ (hpair.trans hU)
    exact add_le_add ((mul_le_of_le_one_left (by positivity) hp').trans
      (div_le_div_of_nonneg_left (by norm_num) hρ hρ'))
      (mul_le_mul_of_nonneg_right hQ' (by norm_num))
  refine le_trans ?_ (hpath.trans hU)
  have hpow : 2*s^4 ≤ 2*T^4 := by gcongr
  exact add_le_add ((mul_le_of_le_one_left (by positivity) hp').trans
    ((div_le_div_of_nonneg_right hpow (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hρ hρ'))) (mul_le_mul hQ' hpow (by positivity) (plane_change_pos).le)

end FromZero.Patch
