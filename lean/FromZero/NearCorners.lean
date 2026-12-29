-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.UnionSurface
public import FromZero.AllHoles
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


open WeakExchange.Absorb Whitney
variable {r m : ℕ} {a z : V d L} {u : Draw d G.q}

lemma near_step (ha : a ∈ G.centers 0) (hz : z ∈ thick G (contour G t) i)
    (hd : torusMaxDist a z ≤ m*G.q) (hr : m+i ≤ r) : a ∈ thick G (contour G t) r := by
  obtain ⟨_,w,hw,hzw⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨ha,w,hw,(Whitney.torusMaxDist_triangle _ z _).trans
    ((Nat.add_le_add hd hzw).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hr))⟩

lemma full_step (ha : a ∈ F G t) (hd : a ∈ thick G (N G t) r) :
    a ∈ thick G (contour G t) r := by
  obtain ⟨hc,z,hz,haz⟩ := Finset.mem_filter.mp hd
  obtain ⟨w,hw,haw⟩ := near_border G ha hz r haz
  refine Finset.mem_filter.mpr ⟨hc,w,?_,haw⟩
  rcases Finset.mem_union.mp hw with h|h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
  exact Finset.mem_union_right _ h

lemma void_five (ha : a ∈ voids G t) (hn : a ∉ thick G (contour G t) 13)
    (u : Draw d G.q) : Absorb.fiveCube d L G.q a ⊆ voidSide G t u := by
  intro x hx
  obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hx
  have hc : a ∈ corners d L G.q := by rw [← base_corners]; exact void_center ha
  have hzc := neighborhood_subset_corners G.grid.divides hc hz
  have he : foot G x = z := (eq_cornerOf_of_mem_cube G.grid.divides hzc hxz).symm
  have hd := (mem_neighborhood_iff G.grid.positive G.grid.divides hc hzc).mp hz
  rw [Whitney.torusMaxDist_comm,← he] at hd
  have hv := void_within ha hn (foot_center G x) (hd.trans (by omega))
  exact by_contra fun h => hn (near_step (void_center ha) (void_outside h hv) hd le_rfl)

lemma surface_near (hm : 20 ≤ G.M) (t : G.Record) :
    surfaceCubes d G.q (voidCore G t) ⊆ nearCubes G t := by
  intro z hz
  obtain ⟨hc,w,hw,hzw⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp (void_surface G t hz)).2
  exact Finset.mem_filter.mpr ⟨hc,w,hw,hzw.trans (Nat.mul_le_mul_right _ (by omega))⟩

lemma dense_band (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (t : G.Record) :
    boundaryCubes G t r ⊆ F G t ∩ thick G (N G t) G.M := by
  rw [← eligible_eq,eligible,boundaryCubes,inside_eq]
  exact (collarBoundary_subset_collar G.grid.positive G.grid.divides (phase G t)
    (by omega : 4 ≤ r)).trans (fun z hz => by
      obtain ⟨hc,hf,hd⟩ := mem_collar_iff.mp hz
      exact mem_collar_iff.mpr ⟨hc,hf,withinDist_mono (by omega) hd⟩)

lemma boundary_near (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (t : G.Record) :
    boundaryCubes G t r ⊆ nearCubes G t := by
  intro a ha
  obtain ⟨hf,hd⟩ := Finset.mem_inter.mp (dense_band hr hm t ha)
  obtain ⟨hc,z,hz,haz⟩ := Finset.mem_filter.mp (full_step hf hd)
  exact Finset.mem_filter.mpr ⟨hc,z,hz,haz.trans (Nat.mul_le_mul_right _ (by omega))⟩

end FromZero.Leaf
