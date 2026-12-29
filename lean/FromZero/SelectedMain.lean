-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SelectedOrigin
public import FromZero.SelectedLeaf
public import FromZero.SelectedEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Selected
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim}

theorem aligned_at_setup (hden : DensityLaw d) {D₀ : Setup}
    (hD : ∀ᶠ U : ℝ in atTop, available d D₀ U)
    (hclean : ∃ K, 0 < K ∧ ∀ᶠ U : ℝ in atTop, CleaningAt d D₀ U K)
    (hsmall : CostAt d D₀) : AlignedLaw d := by
  intro ν hn hn'
  obtain ⟨K,hK,hcl⟩ := hclean
  obtain ⟨b₀,hb₀,a,lim,hch,hs⟩ := hsmall
  let b := min b₀ (ν/8)
  have hb : b ∈ Set.Ioc (0:ℝ) b₀ :=
    ⟨lt_min hb₀.1 (by positivity),min_le_left _ _⟩
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt hb₀.2⟩
  have hbν : 8*b ≤ ν := by linarith only [show b ≤ ν/8 from min_le_right _ _]
  obtain ⟨M,hM,c,hc,hcost⟩ := hs b hb
  have h₅ : lim c ∈ Set.Ioc (0:ℝ) (lim c) := ⟨(hch.1 c hc).1,le_rfl⟩
  obtain ⟨S,hS,hS₁,hS₂⟩ := ((eventually_ge_atTop (4*((M:ℝ)+4))).and
    ((hch.2 b hb' M hM c hc _ h₅).and (hcost c ⟨hc,le_rfl⟩ _ h₅))).exists
  obtain ⟨C,hC,hcost⟩ := hS₂
  have hready : ∀ᶠ U in atTop, ReadyAt d D₀ a b (lim c) S U C K M := by
    filter_upwards [eventually_gt_atTop (0:ℝ),radius_large d,slope_bounds hden,hD,
      hcl,ForWidths.pick hcost,defect_excess_small hden] with U hu hr hm hrot hclean hpay hex
    exact ⟨hu,hr,hm.1.2,hrot,hclean,hpay,fun τ hτ =>
      (hex τ hτ).mono fun _ hL _ hev => hL hev D₀⟩
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.mp hready
  refine ⟨U₀,(hU₀ U₀ le_rfl).positive,?_⟩
  intro ε hε η hη
  obtain ⟨t₀,ht₀,hT⟩ := choose_aligned (D₀ := D₀) (a := a) (c₅ := lim c)
    hC hK hM hS hb' hbν hn hε hη hS₁.1
  exact ⟨t₀,ht₀,fun U hu => hT U (hU₀ U hu)⟩


theorem main_of_selected (h : ∀ d, ProjectedLaw d (setupFor d)) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 := by
  have e := fun d => estimates (h d)
  have hd := main_of_gain fun d => gain_of_fixed (e d) (mass_law d) (charge_law d)
  refine ⟨hd,corollary_from_line hd,fun d => cubes_of_origins (origins_of_aligned (hd d) ?_),
    printed_and_scaled hd⟩
  exact aligned_at_setup (hd d) (setup_available d) (cleaning_at (cleaning_law d) (hd d) _)
    (cost_at_setup (e d))

end FromZero.Selected
