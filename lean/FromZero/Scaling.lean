-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Slope
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {U : ℝ}

lemma inverse_volume (d : Dim) (hu : 0 < U) :
    polaronR d U ^ d.toNat * polaronR d U ^ (-d.toReal) = 1 := by
  have hp := HubbardSurface.polaronR_pos d hu
  rw [Real.rpow_neg hp.le, rpow_dim, mul_inv_cancel₀ (by positivity)]

theorem scaled_of_physical (h : DensityLaw d) : ScaledLaw d := by
  intro ν hn hn'
  filter_upwards [h ν hn hn',eventually_gt_atTop (0:ℝ)] with U hh hu
  obtain ⟨hl,m,hm⟩ := hh
  have hp := HubbardSurface.polaronR_pos d hu
  refine ⟨hl,polaronR d U ^ 2 * m,fun x hx => ?_⟩
  have hy : x * polaronR d U ^ (-d.toReal) ∈ Set.Icc (0:ℝ) ((1-ν)*critical d U) := by
    rw [critical,← mul_assoc]
    exact ⟨mul_nonneg hx.1 (by positivity),mul_le_mul_of_nonneg_right hx.2 (by positivity)⟩
  rw [scaled,hm _ hy]
  linear_combination (polaronR d U ^ 2 * m * x) * inverse_volume d hu

theorem physical_of_scaled (h : ScaledLaw d) : DensityLaw d := by
  intro ν hn hn'
  filter_upwards [h ν hn hn',eventually_gt_atTop (0:ℝ)] with U hh hu
  obtain ⟨hl,m,hm⟩ := hh
  have hp := HubbardSurface.polaronR_pos d hu
  let v := polaronR d U ^ d.toNat
  have hv : 0 < v := pow_pos hp _
  refine ⟨hl,m / polaronR d U ^ 2,fun x hx => ?_⟩
  have hy : v*x ∈ Set.Icc (0:ℝ) ((1-ν)*rhoStarConst d) :=
    ⟨mul_nonneg hv.le hx.1,(mul_le_mul_of_nonneg_left hx.2 hv.le).trans_eq
      (by rw [mul_left_comm]; exact congrArg ((1-ν)*·) (scaled_critical d hu))⟩
  have he := hm _ hy
  rw [scaled, mul_right_comm v x, show v * polaronR d U ^ (-d.toReal) = 1 from
    inverse_volume d hu, one_mul] at he
  change polaronR d U ^ 2 * v * _ = _ at he
  field_simp
  apply mul_right_cancel₀ hv.ne'
  linarith only [he]

theorem printed_and_scaled (h : theorem_1_1) : theorem_7_1 :=
  fun d => ⟨scaled_of_physical (h d),h d⟩

theorem main_from_scaled (h : ∀ d, ScaledLaw d) : theorem_1_1 :=
  fun d => physical_of_scaled (h d)

end FromZero
