-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MainProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Selected
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- Fixed-radius gain on the product grid at every compatible base width in the rounding interval. -/
theorem fixed_radius (d : Dim) : ProjectedLaw d (setupFor d) := by
  cases d
  · exact Layout.planar_fixed
  · exact cubic_fixed

/-- Proposition 6.1 for the circuit constructed here on the prescribed product grids at every compatible rounded width. -/
theorem leaf_bounds (d : Dim) : Estimates d (setupFor d) := estimates (fixed_radius d)

/-- Corollary 7.2 at the same circuit parameters and for all the same compatible widths. -/
theorem expected_costs (d : Dim) : CostAt d (setupFor d) := cost_at_setup (leaf_bounds d)

/-- Corollary 7.2 for any requested positive deficit. As in the proof of
Theorem 7.1 the labels use b at most ν/8. Their charge range contains the
entire requested interval, with both cost bounds on the same grid. -/
theorem expected_for_density (d : Dim) (ν : ℝ) (hn : 0 < ν) :
    ∃ b ∈ Set.Ioo (0:ℝ) (1/8), 8*b ≤ ν ∧ (1-ν) * rhoStarConst d ≤ upper d b ∧
    ∃ a lim, ProductGrid.Chain d (setupFor d) a lim ∧
    ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c₅ ∈ Set.Ioc (0:ℝ) (lim c₄),
    ∀ᶠ S : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ForWidths d S fun U q => SmallCost d (setupFor d) a b c₅ S U C M q := by
  obtain ⟨b₀,hb₀,a,lim,hch,hcost⟩ := expected_costs d
  let b := min b₀ (ν/8)
  have hb : b ∈ Set.Ioc (0:ℝ) b₀ :=
    ⟨lt_min hb₀.1 (by positivity),min_le_left _ _⟩
  have hbν : 8*b ≤ ν := by linarith only [show b ≤ ν/8 from min_le_right _ _]
  exact ⟨b,⟨hb.1,hb.2.trans_lt hb₀.2⟩,hbν,
    mul_le_mul_of_nonneg_right (sub_le_sub_left hbν _) (Sec1.rhoStarConst_pos d).le,
    a,lim,hch,hcost b hb⟩

open Labels Record

/-- Lemma 5.2 for the constructed circuit. The leading constant and the
entire function of the requested width are fixed before b and c₅.
The profile and circuit constants in the two prices are shared. -/
theorem uniform_price (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∃ Cs : ℝ → ℝ, (∀ S, 0 < Cs S) ∧
    ∀ b ∈ Set.Ioc (0:ℝ) (1/8), ∀ c₅ ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L,
    Applies (setupFor d) U Z → ∀ G : Layout d L, Prescribed G → G.growth U →
      G.scale U 0 ∈ Set.Icc S (S+1) →
      NodeBound Z G U ((setupFor d).C/U) b c₅ C (Cs S) := by
  let D := setupFor d
  obtain ⟨T,M,K,ht,hm,hk,hprofile⟩ := profile_control d D.s₀ D.hs
  refine ⟨8 * geomConst d D.s₀ M D.C₀,mul_pos (by norm_num) (geom_pos d D.hs hm D.hc),
    fun S => 8 * pathConst d D.s₀ M K D.C₀ S,
    fun S => mul_pos (by norm_num) (path_pos d D.s₀ hm hk D.hc S),?_⟩
  intro b hb c hc
  filter_upwards [ready_eventual d D.s₀ hm (zero_lt_one.trans_le ht) hb hc] with S hS
  filter_upwards [hS] with U hu
  intro L inst Z hz G hg hgr hbase
  have h₀ := D.hu.trans hz.1
  have hU : 0 < U := by linarith only [h₀]
  have hε : D.C / U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith only [D.hu]) hU.le,(div_le_one hU).mpr hz.1⟩
  obtain ⟨hq,hready⟩ := hu L G hgr hbase
  exact node_estimate h₀ D.hs D.hc hε hz.2.2.1 hb hm hk hg
    (hprofile L G hq) hready

end FromZero.Selected
