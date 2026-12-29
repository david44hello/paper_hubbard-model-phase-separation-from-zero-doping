-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerArithmetic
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
variable {l : ℕ} {D : Cells .d3 L (polaronR .d3 U) w}

lemma mesh_le (hp : CellParams L j l) {ι : Type} [Fintype ι] (B : Region .d3 L)
    (F : Heat.Family ι .d3 L) (Y : Region .d3 L) {R a b y : ℝ}
    (h : ∀ [Flex.Mesh], π.mean (layerBill G W l R μ δ τ B F Y) + a - b ≤ y) :
    meshBill G hp W R μ δ τ B F Y π + a - b ≤ y := by
  rw [sub_le_iff_le_add,← le_sub_iff_add_le]
  refine le_trans ?_ ((meshLaw .d3 L j l).mean_const _).le
  refine Law.mean_le _ fun ω _ => ?_
  let _ : Flex.Mesh := Flex.jitterMesh (validCellParams_iff_cellParams.mpr hp) ω
  exact le_sub_iff_add_le.mpr (sub_le_iff_le_add.mp h)

def layerEnergyMean (P₀ : Recorded .d3 L n) (U : ℝ)
    (A : Region .d3 L) (π : Law (Region .d3 L)) :=
  π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ)

lemma cubic_area_mean (hu : 0 < U) (hg : standard G U) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (hw : 0 < w) (u : Draw .d3 G.q)
    (hπ : SurfaceLaw .d3 (polaronR .d3 U) w 10 G.q (inside G t r) π)
    {a : ℝ} (hA : 10692 * regionFactor G.M (G.scale U 0) / polaronR .d3 U ≤ a)
    (P₀ : Recorded .d3 L n) :
    let A := voidSide G t u
    π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ +
      (boundary .d3 L (I ∪ A)).card / polaronR .d3 U^3) ≤
      layerEnergyMean P₀ U A π + a * area G U t ψ := by
  intro A
  exact surface_mean_split π _ _ fun I hi => (cubic_area hu hg hn hr hm hw u hπ hi).trans
    (mul_le_mul_of_nonneg_right hA (costs_nonneg G hu 0 0 t ψ).1)

end FromZero.Patch
