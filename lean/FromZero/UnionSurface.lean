-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerGeometry
public import ExactHubbard.HeatShape
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open WeakExchange.Absorb Whitney HubbardCoexistence.Phys
variable {I : SetOfSites d L} {r m : ℕ} {y : V d L} {u : Draw d G.q}

open CellSurface
variable {R w : ℝ} {π : Law (Region d L)}

lemma crossing_iff (x : V d L) (A : Region d L) :
    x ∈ rim d A ∪ rim d Aᶜ ↔
      ∃ y, (torusGraph d.toNat L).Adj x y ∧ ¬ (x ∈ A ↔ y ∈ A) := by
  simp only [Finset.mem_union,rim,boundary,Finset.mem_image,Prod.exists,
    Finset.mem_filter,Finset.mem_product,Finset.mem_compl,not_not]
  grind


lemma void_rim (u : Draw d G.q) (hx : x ∈ rim d (voidSide G t u) ∪ rim d (voidSide G t u)ᶜ) :
    foot G x ∈ surfaceCubes d G.q (voidCore G t) := by
  have hs := Low.strip_subset_surfaceCubes (d := d) G.grid.positive
    (show (0:ℝ) ≤ G.q from Nat.cast_nonneg _) (voidCore G t) u
  obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp (hs (Crude.self_subset_thicken le_rfl _ hx))
  rw [foot,← Whitney.eq_cornerOf_of_mem_cube G.grid.divides (Finset.mem_filter.mp hz).1 hxz]
  exact hz

lemma two_rims (u : Draw d G.q) (hw : 0 < w) (hR : 0 < R)
    (h : SurfaceLaw d R w 10 G.q (inside G t r) π) (hi : 0 < π.weight I)
    (x : V d L) (hx : x ∈ rim d (I ∪ voidSide G t u) ∪ rim d (I ∪ voidSide G t u)ᶜ) :
    Outside.siteCorner G.q x ∈ boundaryCubes G t r ∪ surfaceCubes d G.q (voidCore G t) := by
  rw [Whitney.eq_cornerOf_of_mem_cube G.grid.divides
    (Outside.siteCorner_mem_corners G.grid.positive x) (Outside.mem_cube_siteCorner G.grid.positive x)]
  obtain ⟨y,hxy,hh⟩ := (crossing_iff x _).mp hx
  by_cases he : x ∈ I ↔ y ∈ I
  · refine Finset.mem_union_right _ (void_rim u ((crossing_iff x _).mpr ⟨y,hxy,?_⟩))
    exact fun hv => hh (by simp only [Finset.mem_union,he,hv])
  exact Finset.mem_union_left _ (surfaceCubes_subset_collarBoundary _
    (Exterior.rim_corner G.grid hw hR h hi ((crossing_iff x I).mpr ⟨y,hxy,he⟩)))

omit [NeZero L] in
lemma planes_union (A B Y : Region d L) (j : Fin d.toNat) :
    planes d (A ∪ B) Y j ⊆ planes d A Y j ∪ planes d B Y j := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
  by_cases h : x ∈ A ↔ x + Pi.single j 1 ∈ A
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,
      Finset.mem_filter.mpr ⟨hx,fun h' => hn (by simp only [Finset.mem_union,h,h'])⟩,rfl⟩)
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,rfl⟩)

lemma two_planes {s : G.Record} (t : Draw d G.q)
    (h : SurfaceLaw d R w 10 G.q (inside G s r) π) (hi : 0 < π.weight I)
    (z : V d L) (j : Fin d.toNat) :
    ((planes d (I ∪ voidSide G s t) (cube G.q z) j).card : ℝ) ≤ 11 := by
  have hd := G.grid.divides
  let v : V d L := shiftSite t
  have hg := shiftGrid_isTorusGrid (cornerTorusGrid_isTorusGrid d hd) v
  have ho := shiftGrid_isGridUnion (cornerTorusGrid_isGridUnion d hd
    (show outerCorners d L G.q (voidPhase G s) 10 ⊆ corners d L G.q from Finset.filter_subset _ _)) v
  have hb : (planes d (voidSide G s t) (cube G.q z) j).card ≤ 1 :=
    card_planes_le_of_gridUnion hg G.grid.positive (by omega) ho z j
  have ha : (planes d I (cube G.q z) j).card ≤ 10 := by exact_mod_cast (h.1 I hi).2.2.1 z j
  have hc := (Finset.card_le_card (planes_union I (voidSide G s t) (cube G.q z) j)).trans
    (Finset.card_union_le _ _)
  exact_mod_cast hc.trans (Nat.add_le_add ha hb)

end FromZero.Leaf
