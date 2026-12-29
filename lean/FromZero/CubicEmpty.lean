-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MeanIntervals
public import FromZero.SpinRealization
public import ExactHubbard.RawEmpty
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open Labels Leaf Coherent CellSurface FixedU.Marginal Absorb
open Outside (enlargedCorners)
variable {L j l n r h : ℕ} [NeZero L] (G : Layout .d3 L)
    {t : G.Record} {P₀ : Recorded .d3 L n} {T : SpinTable .d3 L}
    {b c w μ τ η δ U : ℝ} {W : Window}
    {D : Cells .d3 L (polaronR .d3 U) w} {a : V .d3 L}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ}

theorem empty_on_surface (hu : 0 < U) (hs : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G) (ho : Supported G U b c t ψ)
    (hh : h ≤ torusSites .d3 L) (hψ : ψ ∈ sectorH .d3 L h) (hn : ‖ψ‖ = 1)
    (u : Draw .d3 G.q)
    (hP : (filled (voidSide G t u) (pureState (d := .d3) ψ hn)).RecordedBy P₀)
    (hg : IsLocalGauge (torusGraph 3 L) g) (hp : CellParams L j l) (hτ : 0 < τ)
    (hT : T.Realizes G hp hτ (voidSide G t u)ᶜ (family P₀ g) D W μ δ η)
    (hw : 1 ≤ w) (hη : 0 < η) (hd : 4*D.k ≤ 3*G.q)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) (ha : a ∈ surfaceCubes .d3 G.q (inside G t r)) :
    let hv := validCellParams_iff_cellParams.mpr hp
    let F := family P₀ g
    recordEmpty hv hτ G.q D η F a ≤
      (216*b + (8/rhoStarConst .d3)*(40/w)^3*(2*η)) * G.scale U 0 ^ 3 +
      (8/rhoStarConst .d3) *
        ∑ z ∈ enlargedCorners .d3 L G.q 1 a, recordBeta hv hτ G.q D η F z := by
  intro hv F
  have hmatch := original_matches (S := T) hn hP hg hT.positions
  have hf (i) (hi : 0 < T.ν.weight i) (z) (hz : z ∈ enlargedCorners .d3 L G.q 1 a) :
      1-b ≤ cubeOcc (T.row i).raw G.grid (polaronR .d3 U) z := by
    have hz' := Finset.mem_filter.mp hz
    have hmem : z ∈ boundaryCubes G t r := Finset.mem_biUnion.mpr ⟨a,ha,
      (mem_neighborhood_iff G.grid.positive G.grid.divides
        (Finset.mem_filter.mp ha).1 hz'.1).mpr hz'.2⟩
    have hz₀ : z ∈ eligible G t := by
      rw [eligible_eq]
      exact dense_band hr hM t hmem
    exact (full_measured hu hs hb ht hh hψ ho hz₀ hmatch i hi).1
  have he := T.ν.mean_le fun i hi =>
    Outside.raw_empty_le G.grid (Nat.le_of_dvd (NeZero.pos L) G.grid.divides)
      hb.1.le (HubbardSurface.polaronR_pos .d3 hu) hw (show 0 ≤ 2*η by positivity)
      D hd (Finset.mem_filter.mp ha).1 (T.row i).raw (T.row i).low (hf i hi)
  simp only [Law.mean_add,Law.mean_const,Law.mean_scale,Law.mean_sum] at he
  dsimp only [hv,F]
  simp_rw [← hT.empty,← hT.bad,show G.scale U 0 = (G.q:ℝ)/polaronR .d3 U by
    simp [Layout.scale,Layout.sideAt,G.base]]
  norm_num [Dim.toNat] at he
  exact he

end FromZero.Patch
