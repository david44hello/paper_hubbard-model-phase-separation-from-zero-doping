-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RadiusTarget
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


lemma scale_J (d : Dim) (hu : 0 < U) :
    polaronR d U ^ 2 * polaronR d U ^ d.toNat * exchangeJ U = 1 := by
  rw [mul_right_comm,exchange_scale d hu,mul_comm,inverse_volume d hu]

/-- The scaled energy at the reference density has the same limiting
slope as at the origin. No linearity interval is assumed. -/
theorem critical_energy (d : Dim) :
    Tendsto (fun U => scaled d U (rhoStarConst d)) atTop
      (𝓝 (kappaConst d * rhoStarConst d)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hρ := Sec1.rhoStarConst_pos d
  let δ := ε / (4 * rhoStarConst d)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    small_exchange.eventually (subcritical_test d hρ le_rfl hδ)] with U hu hh
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hvol := length_vol d hj
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hh hvol
  have hs := scale_J d hu
  let v := polaronR d U ^ 2 * polaronR d U ^ d.toNat
  have hr := HubbardSurface.polaronR_pos d hu
  have hv : 0 < v := by unfold v; positivity
  have h₀ : v * exchangeJ U = 1 := hs
  have h₁ := mul_le_mul_of_nonneg_left hh hv.le
  rw [← abs_of_pos hv,← abs_mul,abs_of_pos hv,mul_sub,mul_left_comm v
      (kappaConst d * rhoStarConst d),h₀,mul_one,mul_left_comm v (2*δ*rhoStarConst d),
      h₀,mul_one] at h₁
  rw [Real.dist_eq,scaled,hvol]
  refine h₁.trans_lt ?_
  have h₂ : 2*δ*rhoStarConst d = ε/2 := by
    unfold δ
    field_simp
    norm_num
  rw [h₂]
  linarith only [he]

end FromZero.Leaf
