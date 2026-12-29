-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerConclusion
public import FromZero.HotGain
public import WeakExchange.FlexSchedule
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
open HubbardCoexistence.Phys.Plaquette
open Exterior (smallCosts smallKinetic)
open WeakExchange.Outside (weightedKinetic weightedOccupation)
variable {L j : ℕ} [NeZero L] (G : Layout .d3 L) {U : ℝ}

def LayerBounds (W : Window) (U b c C₂ Cr μ δ τ e x : ℝ) (hq : 2 ≤ G.q)
    (_hp : CellParams L j (Exterior.side (polaronR .d3 U))) :=
  ∀ {n k r : ℕ} {t : G.Record} {ψ : Vec .d3 L} {P₀ : Recorded .d3 L n}
    {g : TJConf (V .d3 L) → ℝ},
    10 ≤ r → r+10 ≤ G.M → t ∈ Labels.leaves G →
    k ≤ torusSites .d3 L → ψ ∈ sectorH .d3 L k → Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1,
    ∀ u : Draw .d3 G.q, (filled (voidSide G t u) (pureState (d := .d3) ψ hn)).RecordedBy P₀ →
    IsLocalGauge (torusGraph 3 L) g →
    let R := polaronR .d3 U
    let l := Exterior.side R
    let s := G.scale U 0
    let A := voidSide G t u
    let f := filled A (pureState (d := .d3) ψ hn)
    let F := family P₀ g
    let Y := Heat.hotCore .d3 L G.q G.M R C₂ (phase G t) F r
    let v := psiTildeHot G.q Y
    let π := Exterior.law hq j l (inside G t r)
    hotPrice G t r U C₂ F ≤ weightedKinetic .d3 R v F - mZero .d3 U * weightedOccupation v F +
      e * pairs G U t ψ ∧
    ∀ [Flex.Mesh], π.mean (layerBill G W l R μ δ τ A F Y) +
       weightedKinetic .d3 R v F - mZero .d3 U * weightedOccupation v F ≤
      π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ +
        (boundary .d3 L (I ∪ A)).card / R^3) +
      bulkRate Cr μ δ R s l * regionCost G t U ψ hn f +
      changeRate Cr s * f.avg (localVacancies ((changesAt G t r U C₂ F).biUnion (cube G.q))) +
      x / 4 * volume .d3 U L

set_option maxHeartbeats 2000000 in
theorem cubic_bracket {C₂₀ : ℝ} (hbase : 1 ≤ C₂₀) :
    ∃ Cr C₂ : ℝ, 0 < Cr ∧ C₂₀ ≤ C₂ ∧ ∀ e : ℝ, 0 < e → ∀ᶠ U : ℝ in atTop,
      ∀ (_hu : 0 < U) {q N : ℕ} [NeZero N] (W : Window)
      {b w μ δ δ' τ CII x : ℝ},
      let R := polaronR .d3 U
      let l := Exterior.side R
      b ∈ Set.Ioo (0:ℝ) (1/8) → 0 < w → Exterior.Geometry R w q l N →
      1/2 ≤ W.α → W.stop ≤ q → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ →
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 → 0 < x →
      0 ≤ CII → |mZero .d3 U - R^2*μ| ≤ δ' →
      smallKinetic Cr CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (G : Layout .d3 L),
        G.q = q → standard G U → (∀ [Flex.Mesh], Flex.fixed L q l W R δ' CII) →
        ∀ (hq : 2 ≤ G.q) {j : ℕ} (hp : CellParams L j l) (c : ℝ),
        LayerBounds G W U b c C₂ Cr μ δ τ e x hq hp := by
  obtain ⟨Cr,hCr,hlayer⟩ := cubic_layer
  obtain ⟨C₂,h₂,hheat⟩ := hot_gain .d3 hbase
  refine ⟨Cr,C₂,hCr,h₂,?_⟩
  intro e he
  filter_upwards [hheat e he] with U hhot
  intro hu q N inst W b w μ δ δ' τ CII x R l hb hw hgeo hα hstop hs
    hd hd1 hd' hd1' hτ hbond hx hII hsl hkin hcost
  have hR := HubbardSurface.polaronR_pos .d3 hu
  have hloop := (le_add_of_nonneg_left (show 0 ≤ 21*w*R by unfold R; positivity)).trans hgeo.loop
  have hred := hlayer W hα hgeo.read hgeo.pos hgeo.fine hloop hstop hu hb.1 rfl hs
    hd hd1 hd' hd1' hτ hbond (by positivity : 0 < x/4) hII hsl hkin hcost
  filter_upwards [hred] with L hL
  intro instL G heq hstd hfix hq j hp c n k r t ψ P₀ g hr hm ht hk hψ hsu hn u hP hg
    R' l' s A f F Y v π
  refine ⟨hhot hstd hb ht hk hψ hsu hn hP hg hr hm,?_⟩
  intro mesh
  have hmain := hL G heq hfix hp hw (by rw [heq]; exact hgeo.surface)
    (zero_lt_one.trans_le (hbase.trans h₂)) hq hr hm hstd hn u hP hg
  dsimp only at hmain
  rw [rate_identity] at hmain
  unfold s bulkRate
  rw [show G.scale U 0 = (G.q:ℝ)/polaronR .d3 U by simp [Layout.scale,Layout.sideAt,G.base]]
  exact hmain

end FromZero.Patch
