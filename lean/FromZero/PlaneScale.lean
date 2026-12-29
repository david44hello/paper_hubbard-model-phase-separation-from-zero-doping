-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneSpend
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

lemma bulk_square (ht : 0 < T) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ s ∈ Set.Icc (1:ℝ) T,
      0 ≤ planeBulk δ s * weightFactor ∧ planeBulk δ s * weightFactor ≤ a := by
  let C := 3 * SquareTJ.ReductionStep1_2D.step1ExConst2D + 1 + 3*(2+(kappaConst .d2+1))
  have hc : 0 < C := by
    have := Sec1.kappaConst_pos .d2
    have := SquareTJ.ReductionStep1_2D.step1ExConst2D_pos
    unfold C
    positivity
  have hw := weightFactor_pos
  let K := C*T^2*weightFactor
  have hk : 0 < K := by unfold K; positivity
  let δ := min (1/2) (a/K)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  intro s hs
  change 0 ≤ C*δ*s^2*weightFactor ∧ C*δ*s^2*weightFactor ≤ a
  have hv := zero_lt_one.trans_le hs.1
  refine ⟨by positivity,le_trans ?_ ((le_div_iff₀' hk).mp (min_le_right (1/2) (a/K)))⟩
  have h : C*δ*T^2*weightFactor = K*δ := by unfold K; ring
  rw [← h]
  change C*δ*s^2*weightFactor ≤ C*δ*T^2*weightFactor
  have := hs.2
  gcongr

theorem square_spend_eventually (M : ℕ) {H a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ S : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ᶠ U : ℝ in atTop, ∀ s ∈ Set.Icc S (S+1),
      SquareSpend M s U (polaronR .d2 U) (planeBulk δ s * weightFactor)
        (planeChange / s^2) H a e := by
  have hr := radius_tends .d2
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (planeChange * planeWall M / (a/2)),
    eventually_ge_atTop (2 * planeChange * |H|)] with S hs hA hK
  let T := S+1
  have ht : 0 < T := by unfold T; linarith
  have hp := zero_lt_one.trans_le (square_cap_one M ht.le)
  let y := min 1 (a/2/squareCap M T)
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨δ,hδ,hδ',hbulk⟩ := bulk_square ht hy
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large .d2,
    hr.eventually_ge_atTop (1584 * planeRegion M T / a),
    eventually_ge_atTop ((4 / rhoStarConst .d2 + planeChange * 112)/e),
    eventually_ge_atTop ((2*T^4 / rhoStarConst .d2 + planeChange * (2*T^4))/e)]
    with U hu hr₁ hR hpair hpath
  intro s hwidth
  have hs₁ := hs.trans hwidth.1
  obtain ⟨hP,hP'⟩ := hbulk s ⟨hs₁,hwidth.2⟩
  exact square_majorant hs₁ hwidth.2 hu hr₁ ha he hP (hP'.trans (min_le_left _ _))
    ((le_div_iff₀ hp).mp (hP'.trans (min_le_right _ _)))
    ((div_le_iff₀' (half_pos ha)).mp (hA.trans hwidth.1)) (hK.trans hwidth.1)
    ((div_le_iff₀' ha).mp hR) ((div_le_iff₀' he).mp hpair) ((div_le_iff₀' he).mp hpath)

end FromZero.Patch
