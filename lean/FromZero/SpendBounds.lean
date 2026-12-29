-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerConclusion
public import FromZero.CubicComparison
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Leaf
variable {s T R H C a e δ μ U : ℝ} {M l : ℕ}

def turnConst (C : ℝ) := C * (1+1800+1800^2+4^2) / (8*rhoStarConst .d3)

def wallConst (M : ℕ) := 24 * rhoStarConst .d3 * ((2*M+1:ℕ):ℝ)^3

def spendCap (M : ℕ) (T : ℝ) :=
  1 + regionFactor M T + bandCost .d3 M T / rhoStarConst .d3

lemma turn_pos (hc : 0 < C) : 0 < turnConst C := by
  have := Sec1.rhoStarConst_pos .d3
  unfold turnConst
  positivity

lemma cap_one (M : ℕ) (ht : 0 ≤ T) : 1 ≤ spendCap M T :=
  (le_add_of_nonneg_right (factor_nn M T ht)).trans
    (le_add_of_nonneg_right (div_nonneg (band_nn .d3 M ht) (Sec1.rhoStarConst_pos .d3).le))

lemma factor_le (M : ℕ) (hs : 1 ≤ s) (ht : s ≤ T) :
    regionFactor M s ≤ regionFactor M T := by
  have := zero_le_one.trans hs
  unfold regionFactor Contours.thickFactor
  gcongr

lemma region_le (M : ℕ) (hs : 1 ≤ s) (ht : s ≤ T) :
    regionRate M s ≤ spendCap M T := by
  have hρ := Sec1.rhoStarConst_pos .d3
  have hv := zero_le_one.trans hs
  exact add_le_add ((factor_le M hs ht).trans (le_add_of_nonneg_left zero_le_one))
    ((div_le_div_of_nonneg_right (band_mono .d3 M hv ht) (by positivity)).trans
      (div_le_div_of_nonneg_left (band_nn .d3 M (hv.trans ht)) hρ
        (le_mul_of_one_le_right hρ.le (one_le_pow₀ hs))))

lemma turn_eq (C : ℝ) (hs : 1 ≤ s) : changeRate C s = turnConst C / s^2 := by
  have := zero_lt_one.trans_le hs
  have := Sec1.rhoStarConst_pos .d3
  unfold changeRate turnConst
  field_simp

lemma turn_budget (hc : 0 < C) (hs : 1 ≤ s)
    (hA : turnConst C * wallConst M ≤ a/2 * s)
    (hK : 2 * turnConst C * |H| ≤ s) :
    0 ≤ changeRate C s ∧ changeRate C s ≤ turnConst C ∧
    changeRate C s * (24 * (rhoStarConst .d3*s^3) * ((2*M+1:ℕ):ℝ)^3) ≤ a/2 * s^2 ∧
    changeRate C s * H ≤ 1/2 := by
  have ht := turn_pos hc
  have hs' := zero_lt_one.trans_le hs
  rw [turn_eq C hs]
  refine ⟨by positivity,div_le_self ht.le (one_le_pow₀ hs),?_,?_⟩
  · rw [show turnConst C / s^2 * (24 * (rhoStarConst .d3*s^3) * ((2*M+1:ℕ):ℝ)^3) =
        turnConst C * wallConst M * s by unfold wallConst; field_simp]
    exact (mul_le_mul_of_nonneg_right hA hs'.le).trans_eq (by ring)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hK,mul_le_mul_of_nonneg_left (le_abs_self H) ht.le,
    mul_le_mul_of_nonneg_left hs hs'.le]

lemma spend_majorant {P : ℝ} (hc : 0 < C) (hs : 1 ≤ s) (ht : s ≤ T)
    (hu : 0 < U) (hr : 1 ≤ R) (ha : 0 < a) (he : 0 < e)
    (hp : 0 ≤ P) (hp' : P ≤ 1) (hpA : P * spendCap M T ≤ a/2)
    (hA : turnConst C * wallConst M ≤ a/2 * s)
    (hK : 2 * turnConst C * |H| ≤ s)
    (hR : 10692 * regionFactor M T ≤ a * R)
    (hpair : 4 / rhoStarConst .d3 + turnConst C * 508 ≤ e * U)
    (hpath : 2*T^5 / rhoStarConst .d3 + turnConst C * (2*T^5) ≤ e * U) :
    LayerSpend M s U R P (changeRate C s) H a e := by
  have ht' := (zero_lt_one.trans_le hs).trans_le ht
  have hv := zero_lt_one.trans_le hs
  have hρ := Sec1.rhoStarConst_pos .d3
  have hρ' := le_mul_of_one_le_right hρ.le (one_le_pow₀ (n := 3) hs)
  have hU := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le (one_le_pow₀ (n := 2) hr)) he.le
  obtain ⟨hQ,hQ',harea,hkin⟩ := turn_budget hc hs hA hK
  refine ⟨hp,hQ,(div_le_iff₀ (zero_lt_one.trans_le hr)).mpr
    ((mul_le_mul_of_nonneg_left (factor_le M hs ht) (by norm_num)).trans hR),?_,?_,?_,hkin⟩
  · have hbulk := (mul_le_mul_of_nonneg_left (region_le M hs ht) hp).trans hpA
    have hbulk' := hbulk.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := 2) hs))
    linarith only [harea,hbulk']
  · refine le_trans ?_ (hpair.trans hU)
    exact add_le_add ((mul_le_of_le_one_left (by positivity) hp').trans
      (div_le_div_of_nonneg_left (by norm_num) hρ hρ'))
      (mul_le_mul_of_nonneg_right hQ' (by norm_num))
  refine le_trans ?_ (hpath.trans hU)
  have hpow : 2*s^5 ≤ 2*T^5 := by gcongr
  exact add_le_add ((mul_le_of_le_one_left (by positivity) hp').trans
    ((div_le_div_of_nonneg_right hpow (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hρ hρ'))) (mul_le_mul hQ' hpow (by positivity) (turn_pos hc).le)

end FromZero.Patch
