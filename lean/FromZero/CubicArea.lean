-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CubicReduction
public import FromZero.SurfaceVolume
public import WeakExchange.GluePriceExchange
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
variable {L n r h : ℕ} [NeZero L] {G : Layout .d3 L}
    {t : G.Record} {P₀ : Recorded .d3 L n}
    {C C₂ b w U c : ℝ}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ}
    {A I : Region .d3 L} {u : Draw .d3 G.q} {π : Law (Region .d3 L)}

def regionFactor (M : ℕ) (s : ℝ) :=
  Contours.thickFactor .d3 * ((M:ℝ)+2)^3 * s^3

lemma factor_nn (M : ℕ) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ regionFactor M s := by
  unfold regionFactor Contours.thickFactor
  positivity

lemma cubic_area (hu : 0 < U) (hg : standard G U) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (hw : 0 < w) (u : Draw .d3 G.q)
    (hπ : SurfaceLaw .d3 (polaronR .d3 U) w 10 G.q (inside G t r) π) (hi : 0 < π.weight I) :
    ((boundary .d3 L (I ∪ voidSide G t u)).card:ℝ) / polaronR .d3 U ^ 3 ≤
      10692 * regionFactor G.M (G.scale U 0) / polaronR .d3 U * area G U t ψ := by
  have hL : 3 ≤ L := (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) hg.1)
  have hR := HubbardSurface.polaronR_pos .d3 hu
  have hl (z : V .d3 L) (hz : z ∈ corners .d3 L G.q)
      (hx : (cube G.q z ∩ rim .d3 (I ∪ voidSide G t u)).Nonempty) :
      z ∈ nearCubes G t := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨hx,hrim⟩ := Finset.mem_inter.mp hx
    have hs := two_rims u hw hR hπ hi x (Finset.mem_union_left _ hrim)
    have he := Whitney.eq_cornerOf_of_mem_cube G.grid.divides
      (Outside.siteCorner_mem_corners G.grid.positive x) (Outside.mem_cube_siteCorner G.grid.positive x)
    rw [he,← Whitney.eq_cornerOf_of_mem_cube G.grid.divides hz hx] at hs
    exact Finset.union_subset (boundary_near hr hm t) (surface_near hg.2.2.1 t) hs
  have hb := GluePrice.card_boundary_le_surfaceCubes G.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) hL (two_planes u hπ hi) hl
  have hc := near_count (G := G) (t := t) hu hg hn (Finset.Subset.refl (nearCubes G t))
  norm_num [Dim.toNat] at hb hc
  have he := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 10692)) (sq_nonneg _))
  refine (div_le_div_of_nonneg_right he (pow_pos hR 3).le).trans_eq ?_
  rw [area,regionFactor,show G.scale U 0 = (G.q:ℝ) / polaronR .d3 U by
    simp [Layout.scale,Layout.sideAt,G.base]]
  norm_num only [Dim.toNat, Nat.reduceSub]
  field_simp

end FromZero.Patch
