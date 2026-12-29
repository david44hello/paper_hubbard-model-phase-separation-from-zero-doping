-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SpendBounds
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Leaf
variable {s T R H C a e δ μ U : ℝ} {M l : ℕ}

lemma small_bulk (hc : 0 < C) (ht : 0 < T) (hy : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ᶠ R : ℝ in atTop, ∀ s ∈ Set.Icc (1:ℝ) T, ∀ (μ : ℝ) (l : ℕ),
      |R^2*μ| ≤ kappaConst .d3 + 1 → (l:ℝ)/R ≤ 2 / Exterior.root R →
      0 ≤ bulkRate C μ δ R s l ∧ bulkRate C μ δ R s l ≤ a := by
  have hk := Sec1.kappaConst_pos .d3
  let P := C * (1+(kappaConst .d3+1)) * T^3
  have hP : 0 < P := by unfold P; positivity
  let δ := min (1/2) (a/2/P)
  have hd : 0 < δ := by unfold δ; positivity
  have hP' : P*δ ≤ a/2 := (le_div_iff₀' hP).mp (min_le_right _ _)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Exterior.root_grows.eventually_ge_atTop (C * 12 * 2 * T^2 / (a/2))]
    with R hR hroot
  intro s hs μ l hμ hl
  have hr : 0 < Exterior.root R := lt_of_lt_of_le (by positivity) hroot
  have hs' := zero_lt_one.trans_le hs.1
  refine ⟨by unfold bulkRate; positivity,?_⟩
  have h₁ : C * (1+|R^2*μ|) * δ * s^3 ≤ a/2 := by
    refine le_trans ?_ hP'
    unfold P
    rw [mul_right_comm _ δ]
    have := hs.2
    gcongr
  have h₂ : C * 12 * ((l:ℝ)/R) * s^2 ≤ a/2 := by
    refine le_trans (b := C * 12 * (2 / Exterior.root R) * T^2) ?_ ?_
    · have := hs.2
      gcongr
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hr]
    exact (div_le_iff₀' (half_pos hy)).mp hroot
  unfold bulkRate
  linarith only [h₁,h₂]

theorem spend_eventually (M : ℕ) {C H a e : ℝ}
    (hc : 0 < C) (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ S : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ᶠ U : ℝ in atTop, ∀ s ∈ Set.Icc S (S+1), ∀ μ : ℝ,
      let R := polaronR .d3 U
      let l := Exterior.side R
      |R^2*μ| ≤ kappaConst .d3 + 1 → (l:ℝ)/R ≤ 2 / Exterior.root R →
      LayerSpend M s U R (bulkRate C μ δ R s l) (changeRate C s) H a e := by
  have hr := radius_tends .d3
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (turnConst C * wallConst M / (a/2)),
    eventually_ge_atTop (2 * turnConst C * |H|)] with S hs hA hK
  let T := S+1
  have ht : 0 < T := by unfold T; linarith
  have hp := zero_lt_one.trans_le (cap_one M ht.le)
  let y := min 1 (a/2/spendCap M T)
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨δ,hδ,hδ',hbulk⟩ := small_bulk hc ht hy
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large .d3,hr.eventually hbulk,
    hr.eventually_ge_atTop (10692 * regionFactor M T / a),
    eventually_ge_atTop ((4 / rhoStarConst .d3 + turnConst C * 508)/e),
    eventually_ge_atTop ((2*T^5 / rhoStarConst .d3 + turnConst C * (2*T^5))/e)]
    with U hu hr₁ hbulk' hR hpair hpath
  intro s hwidth μ R l hμ hl
  have hs₁ := hs.trans hwidth.1
  obtain ⟨hP,hP'⟩ := hbulk' s ⟨hs₁,hwidth.2⟩ μ l hμ hl
  exact spend_majorant hc hs₁ hwidth.2 hu hr₁ ha he hP (hP'.trans (min_le_left _ _))
    ((le_div_iff₀ hp).mp (hP'.trans (min_le_right _ _)))
    ((div_le_iff₀' (half_pos ha)).mp (hA.trans hwidth.1)) (hK.trans hwidth.1)
    ((div_le_iff₀' ha).mp hR) ((div_le_iff₀' he).mp hpair) ((div_le_iff₀' he).mp hpath)

end FromZero.Patch
