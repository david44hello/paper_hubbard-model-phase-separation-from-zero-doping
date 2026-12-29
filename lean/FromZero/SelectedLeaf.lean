-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SelectedGrid
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Selected
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Leaf Patch ChainRate
variable {d : Dim}

set_option maxHeartbeats 1400000 in
theorem estimates (h : ProjectedLaw d (setupFor d)) : Estimates d (setupFor d) := by
  obtain ⟨b₀,hb₀,α,hα,h₂⟩ := h
  obtain ⟨H,hH,h₁⟩ := first_law d (setupFor d)
  obtain ⟨lim,hlim⟩ := Contours.chain_rate d (setupFor d)
  obtain ⟨R,hR,hch⟩ := (h₁.and hlim).exists
  refine ⟨b₀,hb₀,α,1/80,hα,by norm_num,ChainRate.a d R,lim,hch,H/2,by positivity,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt hb₀.2⟩
  obtain ⟨K,γ,hK,hγ,h₂⟩ := h₂ b hb
  obtain ⟨M,hM,hprice⟩ := choose_radius_range d hb.1 hα hK
  have hp : 0 < unitPrice d b α := mul_pos hα (Real.rpow_pos_of_pos hb.1 _)
  refine ⟨M,hM,min (1/20) (unitPrice d b α) / H,by positivity,?_⟩
  intro δ hd c hc
  have hc' : c ∈ Set.Ioc (0:ℝ) 1 := ⟨hc.1,hc.2.trans (hch.1 δ hd.1).2⟩
  have hδ := (le_div_iff₀' hH).mp hd.2
  have hsl := slack_pos d hb.1 hα
  filter_upwards [hR b hb' M hM δ hd.1 (hδ.trans (min_le_left _ _)) c hc',
    h₂ M hM c hc',eventually_ge_atTop (1:ℝ),eventually_ge_atTop (147456*K/γ)]
    with S hfirst hsecond hS hS'
  obtain ⟨δq,hδq,hsecond⟩ := hsecond
  refine ⟨δq,hδq,?_⟩
  filter_upwards [hfirst,hsecond,affordable_eventually d (setupFor d) M hS
    (by positivity : 0 < priceSlack d b α / 6),setup_available d,radius_large d,
    initial_bounds d,eventually_ge_atTop (24:ℝ),gain_choice d hb' M hS hsl,
    Patch.void_law d (setupFor d) M hM hS hsl,initial_exists d]
    with U hfirst hsecond ha hav hr hμ hu hg hv hi
  have hu' : 0 < U := by linarith only [hu]
  refine ⟨hsecond.1,?_⟩
  intro q hw hpq
  have hsecond := hsecond.2 q hw hpq
  intro m hm k η hη
  filter_upwards [hfirst η hη,hsecond m hm k (η/2) (half_pos hη),hv (η/2) (half_pos hη)]
    with L hfirst hsecond hv
  intro inst Z hz G hG hpr hq'
  have hs : rangeOf G M G.k U S := ⟨hG.1,hG.2.1,rfl,hG.2.2.2⟩
  rw [errorAt_eq G R hb.1.le hc.1.le (unit_volume_pos G hu' 0).le hG.1.2.1]
  refine mean_bound hu' (hδ.trans (min_le_right _ _)) (hfirst Z hz G hs hpr) ?_
  have he := exterior_of_projected hz hu hr hav hμ.1.1 hG.1 (ha L G hs) hα hb'
    (hsecond Z hz G hG hpr hq')
  obtain ⟨h₁,h₂⟩ := hg m hm L G hs
  have hrad := radius_from_exterior hz hu' hG.1 hb' hα hi hm h₁ h₂ (hv Z hz G hs b c) he
  intro n hn t ht ψ hψ hsup hnorm
  have h₃ := (div_le_iff₀' hγ).mp (hS'.trans hG.2.2.2.1)
  rw [← hG.2.1] at hprice hM
  have h₄ := absorb_radius hu' hM hnorm hK.le hγ.le (priceTarget_pos d hb.1 hα).le
    h₃ hprice (hrad n hn t ht ψ hψ hsup hnorm)
  linarith only [h₄]

end FromZero.Selected
