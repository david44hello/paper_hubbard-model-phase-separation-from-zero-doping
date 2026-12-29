-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerMean
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
variable {L j n r h : ℕ} [NeZero L] {G : Layout .d3 L}
    {t : G.Record} {D₀ : Setup} {P₀ : Recorded .d3 L n}
    {C C₂ b w ς ζ τ η δ U m x c μ ε α K γ : ℝ} {Z : Potential .d3 L}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ} {W : Window} {T : SpinTable .d3 L}
    {A I : Region .d3 L} {u : Draw .d3 G.q} {π : Law (Region .d3 L)}

open Outside (weightedKinetic weightedOccupation)
variable {l : ℕ}

set_option maxHeartbeats 1500000 in
theorem collar_at_radius (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ Labels.leaves G) (hh : h ≤ torusSites .d3 L) (hψ : ψ ∈ sectorH .d3 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂) (hα : 0 < α)
    (hP : (filled (voidSide G t u) (pureState (d := .d3) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 3 L) g)
    (hw : 0 < w) (hp : CellParams L j l)
    (hπ : SurfaceLaw .d3 (polaronR .d3 U) w 10 G.q (inside G t r) π)
    (z : V .d3 L → ℝ) (C₀ fee : ℝ) :
    let s := G.scale U 0
    let R := polaronR .d3 U
    let A := voidSide G t u
    let f := filled A (pureState (d := .d3) ψ hn)
    let F := family P₀ g
    let Y := Heat.hotCore .d3 L G.q G.M R C₂ (phase G t) F r
    let v := psiTildeHot G.q Y
    let a := unitPrice .d3 b α
    let e := priceSlack .d3 b α / 16
    (∀ y ∈ corners .d3 L G.q, occupation .d3 (enlarged .d3 L G.q y) F ≤
      1 * Heat.fiveEnergy .d3 R G.q F y + C * ((G.q:ℝ)/R)^3 * nsq F) →
    LayerSpend G.M s U R (bulkRate C₀ μ δ R s l) (changeRate C₀ s) (hotFactor .d3 C C₂) a e →
    hotPrice G t r U C₂ F ≤ weightedKinetic .d3 R v F - mZero .d3 U * weightedOccupation v F +
      e * pairs G U t ψ →
    (∀ [Flex.Mesh], π.mean (layerBill G W l R μ δ τ A F Y) +
       weightedKinetic .d3 R v F - mZero .d3 U * weightedOccupation v F ≤
      π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ +
        (boundary .d3 L (I ∪ A)).card / R^3) +
      bulkRate C₀ μ δ R s l * regionCost G t U ψ hn f +
      changeRate C₀ s * f.avg (localVacancies ((changesAt G t r U C₂ F).biUnion (cube G.q))) +
      x / 4 * volume .d3 U L) →
    9*a*area G U t ψ + γ * (∑ y ∈ earns G t r, z y) ≤
      meshBill G hp W R μ δ τ A F Y π + hotPrice G t r U C₂ F / 2 + fee +
      e * (pairs G U t ψ + path G U b c t ψ) + x / 4 * volume .d3 U L →
    7*a*area G U t ψ + γ * (∑ y ∈ earns G t r, z y) ≤
      layerEnergyMean P₀ U A π + fee + priceSlack .d3 b α / 4 * (pairs G U t ψ + path G U b c t ψ) +
      x / 2 * volume .d3 U L := by
  intro s R A f F Y v a e hocc hsp hhot hraw hgain
  have ht' := pay_layer hu hg hb ht hh hψ hs hn hr hm h₂ hP hG hocc hsp
  have hmean := mesh_le (G := G) (π := π) (W := W) (R := R) (μ := μ) (δ := δ) (τ := τ)
    hp A F Y hraw
  have harea := cubic_area_mean hu hg hn hr hm hw u hπ hsp.surface P₀
  dsimp only [layerEnergyMean] at harea
  rw [Law.mean_add] at hmean harea
  have hwall := le_of_add_le_add_left harea
  have hsl := slack_pos .d3 hb.1 hα
  obtain ⟨_,hd,hpair⟩ := costs_nonneg G hu b c t ψ
  have hb' := layer_arithmetic (show 0 ≤ e by unfold e; positivity) hpair hd hgain hhot hmean hwall ht'
  refine hb'.trans_eq ?_
  unfold layerEnergyMean e
  ring

end FromZero.Patch
