-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DenseAccounting
public import FromZero.CubicComparison
public import FromZero.CubicReduction
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
open Labels Leaf Restore Coherent CellSurface
variable {L j n r h : ℕ} [NeZero L] (G : Layout .d3 L)
    {t : G.Record} {D₀ : Setup} {P₀ : Recorded .d3 L n}
    {C C₂ b w ς ζ τ η δ U m x : ℝ} {Z : Potential .d3 L}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ}

theorem cubic_near (hf : TrialData D₀ Z U m (pressure .d3 U b m+x)) (hx : 0 ≤ x)
    (hδ : 0 ≤ δ) (hq : 2 ≤ G.q) (hτ : 0 < τ)
    (hc : PhysicalComparison D₀ Z U m b C C₂ w ς ζ η x hτ hq)
    (hh : h ≤ torusSites .d3 L) (hψ : ψ ∈ sectorH .d3 L h)
    (hn : ‖ψ‖ = 1) (ha : affordable G D₀ U δ) (hr : 10 ≤ r) (hm : r+10 ≤ G.M)
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (u : Draw .d3 G.q)
    (hp : CellParams L j (Exterior.side (polaronR .d3 U)))
    (hlq : 8*Exterior.side (polaronR .d3 U) ≤ G.q)
    (K : Cells .d3 L (polaronR .d3 U) w) (hd : K.k ∣ G.q) (hoff : K.offset = 0)
    (hP : (filled (voidSide G t u) (pureState (d := .d3) ψ hn)).RecordedBy P₀) :
    let f := filled (voidSide G t u) (pureState (d := .d3) ψ hn)
    let O := inside G t r
    let R := polaronR .d3 U
    let π := Exterior.law hq j (Exterior.side R) O
    let hv := validCellParams_iff_cellParams.mpr hp
    0 ≤ π.mean (denseNet Z U m (pressure .d3 U b m) f) +
      interfaceCost C D₀.C₀ C₂ b w ς ζ η R G.q O K hv hτ (family P₀ g) +
      δ * pairs G U t ψ + x * volume .d3 U L := by
  intro f O R π hv
  refine dense_account (G := G) (t := t) hf hx hδ hh hψ hn ha hr hm u π
    (fun _ hI => snapped_near hp hlq hI)
    (interfaceCost C D₀.C₀ C₂ b w ς ζ η R G.q O K hv hτ (family P₀ g)) ?_ ?_
  · intro hO
    have hs : surfaceCubes .d3 G.q O = ∅ := by
      rcases hO with hO|hO <;> simp [O,hO,surfaceCubes,WeakExchange.thicken,rim,boundary]
    simp [interfaceCost,GlueAverage.firstPrice,GlueAverage.area,hs]
  intro _ h₁ h₂
  have he : denseCubes G t r ⊆ corners .d3 L G.q := by
    rw [← base_corners]
    exact fun _ ha => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
  exact hc (u := canonical (d := .d3)) hg (fun _ => permute_valid _) hp K G.grid hd hoff
    (denseCubes G t r) he h₁ h₂ hP (filled_sector hψ hn hP g)

end FromZero.Patch
