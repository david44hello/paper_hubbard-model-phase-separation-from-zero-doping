-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DebitParameters
public import FromZero.ReadReduction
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
variable {A B F : ℝ}
variable {t : G.Record} {i : ℕ} {δ a : ℝ}
open ChainRate
variable {D : Setup} {k R c₄ : ℝ}

def surfaceInput (d : Dim) (k : ℝ) :=
  ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L],
      ∀ G : Layout d L, standard G U → Prescribed G →
        G.scale U 0 ∈ Set.Icc S (S+1) → paysSurface G U b c k

def seedInput (d : Dim) (D : Setup) (R : ℝ) :=
  ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ m : ℕ, 20 ≤ m → ∀ c₄ : ℝ, 0 < c₄ →
    ∀ c ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, rangeOf G m G.k U S → Prescribed G →
      seedPrice G U b c (D.C/U) c₄ (levelLoss R G U b c G.k)

lemma fits_constants (_hr : 3 ≤ r) (hk : 0 < k) (hA : 0 < A) (hc₄ : 0 < c₄)
    (hc : c ≤ maxSteep r k A c₄) (hR : budgetRate d r A ≤ R) :
    chargeFits (d := d) r k A A c₄ c (tolerance r c₄) R := by
  have ht := tolerance_le r hc₄
  refine ⟨le_rfl,(le_max_left _ _).trans hR,(le_max_right _ _).trans hR,?_,ht⟩
  exact (div_le_iff₀ hk).mpr ((le_div_iff₀' hA).mp (hc.trans (min_le_right _ _)))

/-- All estimates involving the block readings follow from two
geometric bounds on each permitted branch. No further operator
estimate is required in the chain argument. -/
theorem chain_from_geometry (D : Setup) (hk : 0 < k) (hsurf : surfaceInput d k) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ lim : ℝ → ℝ,
    ∀ R ≥ R₀, seedInput d D R → ProductGrid.Chain d D (ChainRate.a d R) lim := by
  obtain ⟨M,T,hm,ht,hp⟩ := read_uniform d D
  let r := D.s₀
  let A := geomConst d r M D.C₀
  have hA : 0 < A := geom_pos d D.hs hm D.hc
  have hR₀ := hA.trans_le (show A ≤ budgetRate d r A from le_max_left _ _)
  refine ⟨_,hR₀,maxSteep r k A,?_⟩
  intro R hR hseed
  refine chain_of_levelLoss (hR₀.le.trans hR) (fun _ => maxSteep_unit r hk hA) ?_
  intro b hb m hm' c₄ hc₄ c hc
  have hb' : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨hb.1,hb.2.le⟩
  have hc' : c ∈ Set.Ioc (0:ℝ) 1 := ⟨hc.1,hc.2.trans (maxSteep_unit r hk hA hc₄).2⟩
  have hδ := tol_pos r hc₄
  have hfit := fits_constants D.hs hk hA hc₄ hc.2 hR
  have hC : 0 < D.C := by linarith only [D.hu]
  have hcost := cheap_eventually d hδ (fineCap_nn d r hm ht D.hc b) hC
    (pathConst d r M T D.C₀) (fun S => (path_pos d r hm ht D.hc S).le)
  filter_upwards [hp b hb' c hc',hsurf b hb c hc',hseed b hb m hm' c₄ hc₄ c hc',
    effects_eventual d hA.le hb.1 hc.1 hδ,hcost] with S h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₁,h₂,h₃,h₅] with U hu hσ hη hcheap
  intro L inst Z hz G hg hpr
  have hS := hg.2.2.2
  have hgr := hg.1.2.1
  exact chain_by_budgets hz hb.1 hc.1 hc₄ hm ht hk hδ hfit (hcheap _ hS)
    (hu L Z hz G hpr hgr hS) (h₄ U L G hS.1 hgr) (hη L G hg hpr)
    (hσ L G hg.1 hpr hS)

end FromZero.Record
