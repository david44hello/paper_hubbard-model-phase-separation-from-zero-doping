-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.End
public import FromZero.Price
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {U : ℝ}

def initial (d : Dim) (U : ℝ) := derivWithin (hubEnergy d U) (Set.Ici 0) 0

/-- The comparison at fixed tolerance is sufficient to rule out a vertical
tangent. No exact affine interval is used in this bound. -/
lemma bounded_ratios (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∃ m : ℝ, ∀ δ ∈ Set.Icc (0:ℝ) 1, m*δ ≤ hubEnergy d U δ := by
  have one := zero_lt_one (α := ℝ)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    small_exchange.eventually (volume_bounds d one),small_exchange.eventually
      (comparison d one)] with U hu hv hc
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  let p := exchangeJ U ^ costExp d
  have hp : 0 < p := Real.rpow_pos_of_pos hj _
  refine ⟨(kappaConst d - 1)*p - p,fun x hx => ?_⟩
  have hlo := (hv (thermodynamic d hj).1).1 x hx
  rw [inv_mul_eq_div, le_div_iff₀ hp] at hlo
  have ht := (abs_le.mp (hc x hx)).1
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at ht
  unfold p
  linarith only [ht,hlo]

lemma derivative_of_lower {f : ℝ → ℝ} (cv : ConvexOn ℝ (Set.Icc 0 1) f) (hz : f 0 = 0)
    {m : ℝ} (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, m*x ≤ f x) :
    HasDerivWithinAt f (derivWithin f (Set.Ici 0) 0) (Set.Ici 0) 0 := by
  have hzero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have sub : Set.Ioo (0:ℝ) 1 ⊆ {x | x ∈ Set.Icc (0:ℝ) 1 ∧ 0 < x} :=
    fun x hx => ⟨⟨hx.1.le,hx.2.le⟩,hx.1⟩
  have hb : BddBelow (slope f 0 '' Set.Ioo (0:ℝ) 1) := by
    refine ⟨m,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [slope_def_field,hz,sub_zero,sub_zero,le_div_iff₀ hx.1]
    exact hm x (sub hx).1
  have hder : HasDerivWithinAt f (sInf (slope f 0 '' Set.Ioo (0:ℝ) 1)) (Set.Ioi 0) 0 :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mpr
      (((cv.monotoneOn_slope_gt hzero).mono sub).tendsto_nhdsWithin_Ioo_right
        (by norm_num) hb)
  rw [hder.Ici_of_Ioi.derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact hder.Ici_of_Ioi

theorem initial_exists (d : Dim) :
    ∀ᶠ U : ℝ in atTop, HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0 := by
  filter_upwards [bounded_ratios d, eventually_gt_atTop (0:ℝ)] with U hm hu
  obtain ⟨m,hm⟩ := hm
  obtain ⟨_,cv,_,hz⟩ := thermodynamicH d hu
  exact derivative_of_lower cv hz hm

theorem initial_support (hu : 0 < U)
    (h : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : initial d U * x ≤ hubEnergy d U x := by
  obtain ⟨_,cv,_,hz⟩ := thermodynamicH d hu
  rcases hx.1.eq_or_lt with hh|hh
  · rw [← hh,hz,mul_zero]
  have hs := cv.le_slope_of_hasDerivWithinAt_Ioi ⟨le_rfl,zero_le_one⟩ hx hh h.Ioi_of_Ici
  rwa [slope_def_field,hz,sub_zero,sub_zero,le_div_iff₀ hh] at hs

lemma tangent_limit {f : ℝ → ℝ} {m : ℝ} (hz : f 0 = 0)
    (h : HasDerivWithinAt f m (Set.Ici 0) 0) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 m) := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp h.Ioi_of_Ici
  exact ht.congr fun x => by rw [slope_def_field,hz,sub_zero,sub_zero]

/-- Evaluate near zero after taking the thermodynamic and depth limits.
Even an arbitrarily small positive slope improvement is impossible. -/
theorem gap_vanishes {f : ℝ → ℝ} {m g c r : ℝ} (hz : f 0 = 0)
    (h : HasDerivWithinAt f m (Set.Ici 0) 0) (hr : 0 < r) (hg : 0 ≤ g) (hc : 0 < c)
    (improve : ∀ x ∈ Set.Ioc (0:ℝ) r, (m + c * min g 1) * x ≤ f x) : g = 0 := by
  have hle : m + c * min g 1 ≤ m := by
    apply ge_of_tendsto (tangent_limit hz h)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with x hx hxr
    exact (le_div_iff₀ hx).2 (improve x ⟨hx,le_of_lt hxr⟩)
  by_contra hn
  linarith only [hle,mul_pos hc (lt_min (lt_of_le_of_ne hg (Ne.symm hn)) zero_lt_one)]

end FromZero
