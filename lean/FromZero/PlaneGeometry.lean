-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarGridPrice2D
public import FromZero.PlaneConditions
public import WeakExchange.ExteriorPeriods
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Assembly2D
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Filter Topology WeakExchange WeakExchange.Absorb WeakExchange.Exterior CellSurface
open SquareTJ SquareTJ.Leaf2D
open SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface
open scoped BigOperators

/-! ### 2D no-reading two-size geometry (zero `readings R` dependency) and aligned cells -/

lemma noread_geometry_2D {R c₀ w S : ℝ} {q : ℕ}
    (hc₀ : 0 < c₀) (hR : 1600 ≤ R) (hRw : 1600 * w / c₀ ≤ R) (hw : 1 ≤ w)
    (hr : 2 ≤ root R) (hrS : 2 * S ≤ root R)
    (hq : 1000 * w ≤ (q : ℝ) / R) (hS : (q : ℝ) / R ≤ S) :
    NoReadGeometry2D R w q (smallCellSide2D R) (largeCellSide2D R c₀ w) := by
  have hp : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have ht : 0 < root R := by linarith
  have h1 : 1 ≤ root R := by linarith
  have hcb := ceil_bounds h1 9
  have hl : 1 ≤ smallCellSide2D R := by
    unfold smallCellSide2D Exterior.side
    exact_mod_cast (one_le_pow₀ h1).trans hcb.1
  have hside_ratio : (smallCellSide2D R : ℝ) / R ≤ 2 / root R := by
    unfold smallCellSide2D Exterior.side
    rw [div_le_div_iff₀ hp ht]
    have hpow : root R ^ 20 = R := root_pow hp.le
    have h10 : root R ^ 9 * root R = root R ^ 10 := by ring
    have h10_le : root R ^ 10 ≤ root R ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
    calc (⌈root R ^ 9⌉₊ : ℝ) * root R ≤ (2 * root R ^ 9) * root R :=
          mul_le_mul_of_nonneg_right hcb.2 ht.le
      _ = 2 * (root R ^ 10) := by ring
      _ ≤ 2 * (root R ^ 20) := by linarith
      _ = 2 * R := by rw [hpow]
  have hsqrt_pos : 0 < Real.sqrt (w * R / c₀) := Real.sqrt_pos.mpr (by positivity)
  have hceil1 : 1 ≤ ⌈Real.sqrt (w * R / c₀)⌉₊ := Nat.one_le_ceil_iff.mpr hsqrt_pos
  have hl₁ : 1 ≤ largeCellSide2D R c₀ w := by
    unfold largeCellSide2D; omega
  have hlo : (smallCellSide2D R : ℝ) ≤ R := by
    have := hside_ratio.trans (div_le_one_of_le₀ hr ht.le)
    linarith [(div_le_iff₀ hp).mp this]
  have hsqrt_le : Real.sqrt (w * R / c₀) ≤ R / 40 := by
    have hsq : w * R / c₀ ≤ (R / 40) ^ 2 := by
      have h1' : 1600 * (w / c₀) ≤ R := by linarith [show 1600 * w / c₀ = 1600 * (w / c₀) by ring]
      have h2' := mul_le_mul_of_nonneg_right h1' hp.le
      nlinarith [show 1600 * (w / c₀) * R = 1600 * (w * R / c₀) by ring]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hlo₁ : (largeCellSide2D R c₀ w : ℝ) ≤ R := by
    unfold largeCellSide2D
    push_cast
    have hc : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ Real.sqrt (w * R / c₀) + 1 :=
      (Nat.ceil_lt_add_one hsqrt_pos.le).le
    linarith
  have hhi : 1000 * w * R ≤ (q : ℝ) := (le_div_iff₀ hp).mp hq
  have hR' : R ≤ w * R := le_mul_of_one_le_left hp.le hw
  refine ⟨hl, hl₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : 8 * (smallCellSide2D R : ℝ) ≤ q)
  · exact_mod_cast (by linarith : 8 * (largeCellSide2D R c₀ w : ℝ) ≤ q)
  · unfold loopLen Dim.toNat
    push_cast
    linarith
  · unfold loopLen Dim.toNat
    push_cast
    linarith
  · linarith
  · refine (mul_le_mul hside_ratio hS (by positivity) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    linarith

lemma aligned_eventually_2D {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (S : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {L q : ℕ} [NeZero L], w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      CorrectPeriod R ρ q → q ∣ L →
      ∃ K : Cells .d2 L R w, K.k ∣ q ∧ K.offset = 0 := by
  filter_upwards [eventually_ge_atTop (8 * S / w / ρ), eventually_gt_atTop (0 : ℝ)] with R h hr
  intro L q _ hlo hhi hp hl
  exact aligned_cells .d2 hr hw hlo hhi (by rw [mul_comm ρ]; exact (div_le_iff₀ hρ).mp h) hp hl

end SquareTJ.Assembly2D
