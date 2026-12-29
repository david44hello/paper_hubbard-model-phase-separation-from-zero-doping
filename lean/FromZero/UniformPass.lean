-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TwoPass
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Circuit
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ}

/-- The loss of exponential weight per layer and a common bound on
the coefficients depend only on the lattice dimension. -/
def widthLoss (d : Dim) := (2 * (colorCount d:ℝ))⁻¹

lemma widthLoss_pos (d : Dim) : 0 < widthLoss d := by
  have hp := colorCount_pos d
  unfold widthLoss
  positivity

def baseCap (d : Dim) := max (hopCap d) (shortLayerCap d)
def runCap (d : Dim) := 2 * baseCap d + 32 * baseCap d / widthLoss d

lemma baseCap_pos (d : Dim) : 0 < baseCap d :=
  (shortLayerCap_pos d).trans_le (le_max_right _ _)

lemma runCap_pos (d : Dim) : 0 < runCap d := by
  have hc := baseCap_pos d
  have hs := widthLoss_pos d
  unfold runCap
  positivity

lemma cap_bounds (d : Dim) :
    baseCap d ≤ runCap d ∧ 2 * baseCap d ≤ runCap d ∧
      32 * baseCap d / widthLoss d ≤ runCap d := by
  have hc := baseCap_pos d
  have hs := widthLoss_pos d
  have ht : 0 < 32 * baseCap d / widthLoss d := by positivity
  unfold runCap
  constructor
  · linarith
  constructor <;> linarith

lemma first_span (d : Dim) : ((2*colorCount d:ℕ):ℝ) * widthLoss d = 1 := by
  have hp := colorCount_pos d
  unfold widthLoss
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma second_span (d : Dim) : (colorCount d:ℝ) * widthLoss d ≤ 1 := by
  rw [← first_span d]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show colorCount d ≤ 2*colorCount d by omega)) (widthLoss_pos d).le

theorem first_budget (hL : 4 ∣ L) (hu : 0 < U) :
    budgets (roundOne d hL U) U 2 (widthLoss d) (runCap d) (runCap d/U) := by
  intro p hp
  obtain ⟨h,ha,hv⟩ := first_piece hL hu hp
  have h₀ : hopCap d ≤ baseCap d := le_max_left _ _
  refine ⟨h,?_,hv.trans (h₀.trans (cap_bounds d).1)⟩
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0:ℝ) ≤ 16)) (widthLoss_pos d).le) ?_
  rw [show 16 * (2/U * hopCap d) / widthLoss d = (32*hopCap d / widthLoss d)/U by ring]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ (by norm_num)) (widthLoss_pos d).le).trans
      (cap_bounds d).2.2) hu.le

theorem second_budget (hL : 4 ∣ L) (hu : 1 ≤ U) :
    budgets (roundTwo d hL U) U 1 (widthLoss d) (runCap d) (runCap d/U^2) := by
  intro p hp
  have hpos := zero_lt_one.trans_le hu
  obtain ⟨h,ha,hv⟩ := second_piece hL hpos hp
  have h₀ : shortLayerCap d ≤ baseCap d := le_max_right _ _
  have h₁ := div_le_self (shortLayerCap_pos d).le hu
  refine ⟨h,?_,hv.trans (h₁.trans (h₀.trans (cap_bounds d).1))⟩
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0:ℝ) ≤ 16)) (widthLoss_pos d).le) ?_
  rw [show 16 * (2/U * (shortLayerCap d/U)) / widthLoss d =
    (32 * shortLayerCap d / widthLoss d)/U^2 by ring]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ (by norm_num)) (widthLoss_pos d).le).trans
      (cap_bounds d).2.2) (sq_nonneg U)

def firstCap (d : Dim) := boundAfter (runCap d) (2 * colorCount d) (baseCap d)
def totalCap (d : Dim) := boundAfter (runCap d) (colorCount d) (firstCap d)

theorem first_estimate (hL : 4 ∣ L) (hu : 0 < U) (hs : runCap d/U ≤ 1/2) :
    let F := execute (roundOne d hL U) hops
    SupportedFamily F ∧ weight 1 F ≤ firstCap d ∧
      weight 1 (F - firstCorrected d L U) ≤ firstCap d/U^2 := by
  have hi : Approx 2 U (baseCap d) (hops : Family d L) hops 0 := by
    have hp := baseCap_pos d
    refine ⟨hop_family d L,(hops_weight d L).trans (le_max_left _ _),?_,?_⟩
    · rw [sub_self,zero_weight]
      positivity
    · rw [add_zero,sub_self,zero_weight]
      positivity
  have hr : (↑(roundOne d hL U).length:ℝ)*widthLoss d = 1 := by
    rw [first_length,first_span]
  have he := first_iterate hu (runCap_pos d) (baseCap_pos d) (widthLoss_pos d)
    (hr.le.trans (by norm_num : (1:ℝ) ≤ 2)) hs (first_budget hL hu) hi
  rw [hr,first_model,first_length,show (2:ℝ)-1 = 1 by norm_num] at he
  exact ⟨he.supp,he.size,he.second⟩

def program (d : Dim) (hL : 4 ∣ L) (U : ℝ) := roundOne d hL U ++ roundTwo d hL U

lemma program_length (hL : 4 ∣ L) (U : ℝ) :
    (program d hL U).length = 3 * colorCount d := by
  rw [program,List.length_append,first_length,second_length]
  omega

theorem two_pass_estimate (hL : 4 ∣ L) (hu : 1 ≤ U) (hs : runCap d/U ≤ 1/2) :
    weight 0 (execute (program d hL U) hops - second d L U) ≤ totalCap d / U^2 := by
  have hpos := zero_lt_one.trans_le hu
  have hr : (↑(roundTwo d hL U).length:ℝ)*widthLoss d ≤ 1 := by
    rw [second_length]
    exact second_span d
  have hs' := (div_le_div_of_nonneg_left (runCap_pos d).le hpos (le_self_pow₀ hu
    (by decide : (2:ℕ) ≠ 0))).trans hs
  obtain ⟨hf,hb,he⟩ := first_estimate hL hpos hs
  have hp : 0 < firstCap d := boundAfter_pos (runCap_pos d) (baseCap_pos d) _
  have h := second_iterate hpos (runCap_pos d) hp (widthLoss_pos d) hr hs'
    (second_budget hL hu) hf hb he
  rw [second_model,second_length] at h
  rw [program,execute_append]
  exact (weight_mono (sub_nonneg.mpr (second_span d)) _).trans h

end FromZero.Circuit
