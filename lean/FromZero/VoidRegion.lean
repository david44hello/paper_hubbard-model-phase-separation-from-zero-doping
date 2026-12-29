-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.VoidFront
public import FromZero.LocalDefect
public import ExactHubbard.LowGeometry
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
variable {I : SetOfSites d L} {r m : ℕ} {y : V d L}

def voidPhase (G : Layout d L) (t : G.Record) (x : V d L) : Kind :=
  if x ∈ voids G t then .full else .void

lemma void_rich (G : Layout d L) (t : G.Record) (x : V d L) :
    (voidPhase G t x).rich ↔ x ∈ voids G t := by
  unfold voidPhase Kind.rich
  split <;> simp_all

def voidCore (G : Layout d L) (t : G.Record) :=
  outerRegion d L G.q (voidPhase G t) 10

lemma void_grid (G : Layout d L) (t : G.Record) :
    Low.GridRegion d G.q (voidCore G t) :=
  ⟨outerCorners d L G.q (voidPhase G t) 10,Finset.filter_subset _ _,rfl⟩

lemma far_void {r : ℕ} (hx : x ∈ corners d L G.q)
    (h : ¬withinDist d L G.q (voidPhase G t) r x) :
    x ∈ voids G t := by
  rw [← void_rich]
  by_contra hn
  exact h ⟨x,hx,hn,by simp⟩

lemma void_surface (G : Layout d L) (t : G.Record) :
    surfaceCubes d G.q (voidCore G t) ⊆ voids G t ∩ thick G (contour G t) 13 := by
  intro z hz
  have hc : z ∈ corners d L G.q := (Finset.mem_filter.mp hz).1
  have hh := surfaceCubes_outerRegion_dist G.grid.positive G.grid.divides
    (voidPhase G t) (by decide : 3 ≤ 10) hz
  have hv := far_void hc hh.2
  obtain ⟨a,ha,hna,hza⟩ := hh.1
  rw [void_rich] at hna
  exact Finset.mem_inter.mpr ⟨hv,Finset.mem_filter.mpr ⟨void_center hv,
    void_front hv (by rwa [base_corners] : a ∈ G.centers 0) hna hza⟩⟩

lemma near_void_surface (hM : 20 ≤ G.M)
    (hx : x ∈ (surfaceCubes d G.q (voidCore G t)).biUnion (cube G.q)) :
    x ∈ voidSites G t ∩ collar G t := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hv,hh⟩ := Finset.mem_inter.mp (void_surface G t ha)
  obtain ⟨hc,z,hz,haz⟩ := Finset.mem_filter.mp hh
  exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a,hv,hx⟩,
    Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨hc,z,hz,
      haz.trans (Nat.mul_le_mul_right G.q (by omega))⟩,hx⟩⟩

def strip (I : SetOfSites d L) (r : ℕ) :=
  thicken d (r:ℝ) (rim d I ∪ rim d Iᶜ)

theorem void_strip (hM : 20 ≤ G.M) (hr : r ≤ G.q)
    (u : Draw d G.q) (t : G.Record) :
    strip (Low.translated (voidCore G t) u) r ⊆ voidSites G t ∩ collar G t := by
  have hh := Low.strip_subset_surfaceCubes G.grid.positive
    (Nat.cast_le (α := ℝ) |>.mpr hr) (voidCore G t) u
  exact fun _ hx => near_void_surface hM (hh hx)

end FromZero.Leaf
