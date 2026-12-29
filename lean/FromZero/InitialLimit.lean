-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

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

variable {ε : ℝ}

/-- A comparison on an interval of positive length, without any
assumption of exact linearity, controls the right derivative. -/
lemma squeeze_slope (d : Dim) (he : 0 < ε) :
    ∀ᶠ U : ℝ in atTop,
    kappaConst d - 2*ε ≤ mZero d U ∧ mZero d U ≤ kappaConst d + ε := by
  filter_upwards [initial_exists d,eventually_gt_atTop (0:ℝ),
    small_exchange.eventually (volume_bounds d he),
    small_exchange.eventually (comparison d he)] with U hi hu hv hc
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  let p := exchangeJ U ^ costExp d
  have hp : 0 < p := Real.rpow_pos_of_pos hj _
  have hd : 0 < rhoStarConst d * exchangeJ U ^ densExp d :=
    mul_pos (Sec1.rhoStarConst_pos d) (Real.rpow_pos_of_pos hj _)
  have h₁ := hv (thermodynamic d hj).1
  have ht := tangent_limit (thermodynamicH d hu).2.2.2 hi
  have hr := length_sq d hj
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hc hr
  have hlow : (kappaConst d - 2*ε)*p ≤ initial d U := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ hδ hδ'
    have hm : δ ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hδ,le_of_lt hδ'⟩
    have hlo := h₁.1 δ hm
    rw [inv_mul_eq_div,le_div_iff₀ hp] at hlo
    have hh := (abs_le.mp (hc δ hm)).1
    rw [le_div_iff₀ hδ]
    unfold p
    linarith only [hlo,hh]
  have hupp : initial d U ≤ (kappaConst d + ε)*p := by
    let δ := min 1 (rhoStarConst d * exchangeJ U ^ densExp d)
    have hδ : 0 < δ := lt_min zero_lt_one hd
    have hm : δ ∈ Set.Icc (0:ℝ) 1 := ⟨hδ.le,min_le_left _ _⟩
    have hhi := h₁.2 δ ⟨hδ.le,min_le_right _ _⟩
    rw [inv_mul_eq_div,div_le_iff₀ hp] at hhi
    have hh := (abs_le.mp (hc δ hm)).2
    apply le_of_mul_le_mul_right _ hδ
    unfold p
    linarith only [initial_support hu hi δ hm,hhi,hh]
  change _ ≤ polaronR d U ^ 2 * initial d U ∧ polaronR d U ^ 2 * initial d U ≤ _
  rw [hr,inv_mul_eq_div]
  exact ⟨(le_div_iff₀ hp).mpr hlow,(div_le_iff₀ hp).mpr hupp⟩

theorem initial_limit (d : Dim) : Tendsto (mZero d) atTop (𝓝 (kappaConst d)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [squeeze_slope d (show 0 < ε/3 by positivity)] with U h
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,h.1,h.2]

theorem initial_bounds (d : Dim) :
    ∀ᶠ U : ℝ in atTop, mZero d U ∈ Set.Icc (0:ℝ) (kappaConst d + 1) ∧
      0 ≤ initial d U := by
  filter_upwards [(initial_limit d).eventually (Ioo_mem_nhds
    (Sec1.kappaConst_pos d) (lt_add_one _))] with U hu
  exact ⟨⟨hu.1.le,hu.2.le⟩, (pos_of_mul_pos_right
    (show 0 < polaronR d U ^ 2 * initial d U from hu.1) (sq_nonneg _)).le⟩

end FromZero.Leaf
