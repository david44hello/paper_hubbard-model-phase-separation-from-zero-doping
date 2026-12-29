-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BranchBudget
public import FromZero.PaySummation
public import FromZero.SurfaceFirst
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
variable {k R c₄ : ℝ} {D : Setup}

def paysSurface (G : Layout d L) (U b c k : ℝ) :=
  ∀ t ∈ leaves G, ∀ X, allowed (defects (d := d) X) → amp G U b c t X ≠ 0 →
    surfaceControl G U b k t X

lemma surface_of_contour (hu : 0 < U)
    (hp : ∀ t ∈ leaves G, ∀ X, allowed (defects (d := d) X) → amp G U b c t X ≠ 0 →
      ContourBound G U b k A B t X) :
    paysSurface G U b c k := by
  intro t ht X ha hx
  obtain ⟨h₁,h₂,_⟩ := hp t ht X ha hx
  exact ⟨surface_first hu h₁ (fun _ hi => pay_base_sum hu hi t X),
    surface_second hu h₂ (fun _ hi => pay_triple_sum hu hi t X)⟩

lemma fineCap_nn (d : Dim) (r : ℕ) (hm : 0 < M) (hk : 0 < K) (hc : 0 < C₀) (b : ℝ) :
    0 ≤ fineCap d r M K C₀ b := by
  have hH := zero_lt_one.trans_le (totalCost_ge d hc)
  have hρ := Sec1.rhoStarConst_pos d
  unfold fineCap gradientConstant
  dsimp only
  positivity

theorem chain_by_budgets {T : ℝ} (hz : Applies D U Z) (hb : 0 < b) (hc : 0 < c) (hc₄ : 0 < c₄)
    (hm : 0 < M) (ht : 0 < T)
    (hk : 0 < k) (hδ : 0 < δ)
    (hfit : chargeFits (d := d) D.s₀ k (geomConst d D.s₀ M D.C₀) K c₄ c δ R)
    (hcost : cheap d (pathConst d D.s₀ M T D.C₀ S) (fineCap d D.s₀ M T D.C₀ b) D.C U (G.scale U 0) δ)
    (hgood : goodBlockPrice D G Z U b c M T S)
    (hd : effectsSmall G U b c K δ)
    (hseed : seedPrice G U b c (D.C/U) c₄ (levelLoss R G U b c G.k))
    (hsurf : paysSurface G U b c k) :
    ChainBound G Z U (D.C/U) b c₄ c (levelLoss R G U b c G.k) := by
  refine ⟨?_,hseed⟩
  intro h hh ψ hψ hnorm
  have hC : 0 < D.C := by linarith only [D.hu]
  have hu := hC.trans_le hz.1
  have hf := fits_price hu hb hc hc₄ (geom_pos d D.hs hm D.hc).le (path_pos d D.s₀ hm ht D.hc S).le
    (fineCap_nn d D.s₀ hm ht D.hc b) hC.le hk hδ hfit hgood.1 hcost hgood.2.1 hd hseed hsurf hh
  exact chain_cost G (blockDebit_none G D.s₀ U b c (D.C/U) D.C₀ M T S)
    (hgood.2.2 h hh) hf hψ hnorm

end FromZero.Record
