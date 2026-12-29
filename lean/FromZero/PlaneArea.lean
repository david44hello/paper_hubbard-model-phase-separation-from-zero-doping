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
variable {L n r h : ℕ} [NeZero L] {G : Layout .d2 L}
    {t : G.Record} {P₀ : Recorded .d2 L n}
    {C C₂ b w U c : ℝ}
    {ψ : Vec .d2 L} {g : TJConf (V .d2 L) → ℝ}
    {A I : Region .d2 L} {u : Draw .d2 G.q} {π : Law (Region .d2 L)}

def planeRegion (M : ℕ) (s : ℝ) :=
  Contours.thickFactor .d2 * ((M:ℝ)+2)^2 * s^2

lemma plane_region_nn (M : ℕ) (s : ℝ) : 0 ≤ planeRegion M s := by
  unfold planeRegion Contours.thickFactor
  positivity

lemma square_area (hu : 0 < U) (hg : standard G U) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (hw : 0 < w) (u : Draw .d2 G.q)
    (hπ : SurfaceLaw .d2 (polaronR .d2 U) w 10 G.q (inside G t r) π) (hi : 0 < π.weight I) :
    ((boundary .d2 L (I ∪ voidSide G t u)).card:ℝ) / polaronR .d2 U ^ 2 ≤
      1584 * planeRegion G.M (G.scale U 0) / polaronR .d2 U * area G U t ψ := by
  have hL : 3 ≤ L := (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) hg.1)
  have hR := HubbardSurface.polaronR_pos .d2 hu
  have hl (z : V .d2 L) (hz : z ∈ corners .d2 L G.q)
      (hx : (cube G.q z ∩ rim .d2 (I ∪ voidSide G t u)).Nonempty) :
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
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1584)) (Nat.cast_nonneg (α := ℝ) G.q))
  refine (div_le_div_of_nonneg_right he (pow_pos hR 2).le).trans_eq ?_
  rw [area,planeRegion,show G.scale U 0 = (G.q:ℝ) / polaronR .d2 U by
    simp [Layout.scale,Layout.sideAt,G.base]]
  norm_num only [Dim.toNat, Nat.reduceSub]
  field_simp

end FromZero.Patch
