-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneMesh
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Leaf
variable {c : ℝ}
lemma planar_b_small (A : ℝ) (hc : 0 < c) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₁,
    ∀ w : ℝ, 1/b ≤ w → A*(1/w+b) ≤ priceTarget .d2 b c := by
  let D := Dim.d2
  let T := 2*(1+|A|)*61450*gridFactor D
  have hgrid := grid_factor_pos D
  have ht : 0 < T := by unfold T; positivity
  have hd := Sec1.dim_toReal_pos D
  refine ⟨(c/T)^D.toReal,by positivity,?_⟩
  intro b hb w hw
  have hq := hb.1
  have hw' := (one_div_pos.mpr hq).trans_le hw
  have hi : 1/w ≤ b := by rw [div_le_iff₀ hw']; exact (div_le_iff₀' hq).mp hw
  have h₁ := Real.rpow_le_rpow hq.le hb.2 (show 0 ≤ 1/D.toReal by positivity)
  rw [← Real.rpow_mul (div_pos hc ht).le,mul_one_div_cancel hd.ne',Real.rpow_one,
    le_div_iff₀ ht] at h₁
  have h₂ : T*b ≤ c*b^((D.toReal-1)/D.toReal) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity :
      0 ≤ b ^ ((D.toReal-1)/D.toReal)))
    rw [mul_comm _ T,mul_assoc T (b ^ (1/D.toReal)),← Real.rpow_add hq,← add_div,
      show 1+(D.toReal-1) = D.toReal by ring,div_self hd.ne',Real.rpow_one]
  have h₃ : A*(1/w+b) ≤ (1+|A|)*(2*b) :=
    mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
      (by linarith only [hi]) (by positivity) (by positivity)
  refine h₃.trans ?_
  rw [priceTarget,unitPrice,le_div_iff₀ (by norm_num : (0:ℝ) < 61450),le_div_iff₀ (grid_factor_pos .d2)]
  refine le_trans (le_of_eq ?_) h₂
  unfold T D
  ring

end FromZero.Patch
