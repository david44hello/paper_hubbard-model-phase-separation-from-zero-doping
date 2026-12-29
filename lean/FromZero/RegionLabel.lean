-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SecondTarget
public import WeakExchange.AbsorbRadii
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

open WeakExchange.Absorb Clean HubbardCoexistence.Phys
variable {ψ : Vec d L} {K γ τ α : ℝ} {M r : ℕ}

/-- The unlabelled and full base cubes make up the rich side.
This two-valued function is used only for the geometry of the cut. -/
def phase (G : Layout d L) (t : G.Record) (a : V d L) : Kind :=
  if a ∈ F G t then .full else .void

lemma rich_iff (G : Layout d L) (t : G.Record) (a : V d L) :
    (phase G t a).rich ↔ a ∈ F G t := by
  unfold phase Kind.rich
  split <;> simp_all

lemma sparse_iff (t : G.Record) (hx : x ∈ G.centers 0) :
    (phase G t x).sparse ↔ x ∈ N G t := by
  by_cases h : x ∈ N G t <;> simp [phase,Kind.sparse,F,h,hx]

lemma within_iff (t : G.Record) (r : ℕ) (hx : x ∈ G.centers 0) :
    withinDist d L G.q (phase G t) r x ↔ x ∈ thick G (N G t) r := by
  rw [withinDist,thick,Finset.mem_filter,← base_corners]
  constructor
  · rintro ⟨y,hy,hr,hd⟩
    rw [rich_iff] at hr
    exact ⟨hx,y,by_contra (fun h => hr (Finset.mem_sdiff.mpr ⟨hy,h⟩)),hd⟩
  rintro ⟨_,y,hy,hd⟩
  refine ⟨y,((in_cells G (s := t) fine _).mp hy).1,?_,hd⟩
  rw [rich_iff]
  exact fun h => (Finset.mem_sdiff.mp h).2 hy

def denseCubes (G : Layout d L) (t : G.Record) (r : ℕ) :=
  F G t \ thick G (N G t) r

def inside (G : Layout d L) (t : G.Record) (r : ℕ) :=
  (denseCubes G t r).biUnion (cube G.q)

lemma outer_eq (G : Layout d L) (t : G.Record) (r : ℕ) :
    outerCorners d L G.q (phase G t) r = denseCubes G t r := by
  ext x
  rw [outerCorners,← base_corners,Finset.mem_filter,denseCubes,Finset.mem_sdiff]
  constructor
  · rintro ⟨hx,h⟩
    rw [within_iff t r hx] at h
    refine ⟨Finset.mem_sdiff.mpr ⟨hx,fun hn => h ?_⟩,h⟩
    exact Finset.mem_filter.mpr ⟨hx,x,hn,by rw [Whitney.torusMaxDist_self]; omega⟩
  rintro ⟨hf,h⟩
  have hx := (Finset.mem_sdiff.mp hf).1
  exact ⟨hx,fun he => h ((within_iff t r hx).mp he)⟩

lemma inside_eq (G : Layout d L) (t : G.Record) (r : ℕ) :
    inside G t r = outerRegion d L G.q (phase G t) r := by
  rw [outerRegion,outer_eq]
  rfl

def boundaryCubes (G : Layout d L) (t : G.Record) (r : ℕ) :=
  collarBoundary d G.q (inside G t r)

def eligible (G : Layout d L) (t : G.Record) :=
  WeakExchange.collar d L G.q G.M (phase G t)

def earns (G : Layout d L) (t : G.Record) (r : ℕ) :=
  (eligible G t).filter (withinDist d L G.q (phase G t) (r-9))

lemma eligible_eq (G : Layout d L) (t : G.Record) :
    eligible G t = F G t ∩ thick G (N G t) G.M := by
  ext a
  rw [eligible,WeakExchange.collar,Finset.mem_filter,Finset.mem_inter]
  change (a ∈ corners d L G.q ∧ (phase G t a).rich ∧
    withinDist d L G.q (phase G t) G.M a) ↔ _
  rw [← base_corners,rich_iff]
  exact ⟨fun h => ⟨h.2.1,(within_iff t _ h.1).mp h.2.2⟩,fun h =>
    ⟨(Finset.mem_sdiff.mp h.1).1,h.1,(within_iff t _ (Finset.mem_sdiff.mp h.1).1).mpr h.2⟩⟩

end FromZero.Leaf
