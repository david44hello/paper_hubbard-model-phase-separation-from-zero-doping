-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NodeEstimate
public import FromZero.ReadyAt
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match

/-- Lemma 5.2 on the product cutoffs in the construction. -/
theorem product_price (d : Dim) : ProductGrid.PriceLaw d := by
  intro D
  obtain ⟨C,M,K,hc,hm,hk,hprofile⟩ := profile_control d D.s₀ D.hs
  refine ⟨8 * geomConst d D.s₀ M D.C₀,mul_pos (by norm_num) (geom_pos d D.hs hm D.hc),?_⟩
  intro b hb c hcc
  filter_upwards [ready_eventual d D.s₀ hm (zero_lt_one.trans_le hc) hb hcc] with S hs
  refine ⟨8 * pathConst d D.s₀ M K D.C₀ S,
    mul_pos (by norm_num) (path_pos d D.s₀ hm hk D.hc S),?_⟩
  filter_upwards [hs] with U hu
  intro L inst Z hz G hg hg' hS
  have h₀ := D.hu.trans hz.1
  have hU : 0 < U := by linarith only [h₀]
  have hε : D.C / U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith only [D.hu]) hU.le,(div_le_one hU).mpr hz.1⟩
  obtain ⟨hq,hready⟩ := hu L G hg' hS
  exact node_estimate h₀ D.hs D.hc hε hz.2.2.1 hb hm hk hg
    (hprofile L G hq) hready

end FromZero.Record
