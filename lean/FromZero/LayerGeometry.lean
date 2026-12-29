-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.VoidRegion
public import WeakExchange.ExteriorShape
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

abbrev voidSide (G : Layout d L) (t : G.Record) (u : Draw d G.q) :=
  Low.translated (voidCore G t) u

lemma draw_dist (u : Draw d G.q) (x : V d L) :
    torusMaxDist x (x - CellSurface.shiftSite u) ≤ 1*G.q := by
  let v : V d L := CellSurface.shiftSite u
  have he : torusMaxDist x (x - v) = torusMaxDist v 0 := by
    simpa only [sub_sub_cancel,sub_self] using
      (Whitney.torusMaxDist_sub_right x (x - v) (x - v)).symm
  rw [one_mul,he,Whitney.torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun j _ => ?_
  unfold Whitney.coordDist
  simp only [Pi.zero_apply,sub_zero,v,CellSurface.shiftSite]
  exact (min_le_left _ _).trans ((ZMod.val_natCast L (u j).val).le.trans
    ((Nat.mod_le _ _).trans (u j).isLt.le))

lemma void_side_near (hx : x ∈ voidSide G t u) (hy : y ∈ G.centers 0)
    (hd : torusMaxDist (foot G x) y ≤ 9*G.q) : y ∈ voids G t := by
  rw [voidSide,Low.translated,CellSurface.mem_shiftRegion,voidCore,
    mem_outerRegion_iff G.grid.positive G.grid.divides] at hx
  have hh := foot_near (G := G) (draw_dist u x)
  rw [Whitney.torusMaxDist_comm] at hh
  by_contra hn
  rw [← void_rich] at hn
  rw [base_corners] at hy
  exact hx ⟨y,hy,hn,(Whitney.torusMaxDist_triangle _ (foot G x) _).trans
    ((Nat.add_le_add hh hd).trans (by omega))⟩

lemma void_nearby (hx : x ∈ voidSide G t u) (hd : torusMaxDist x y ≤ 9*G.q) :
    foot G y ∈ voids G t :=
  void_side_near hx (foot_center G y) (foot_near hd)

lemma void_nonfull (hx : x ∈ voids G t) : x ∈ N G t := by
  obtain ⟨hc,he⟩ := (in_cells G (s := t) (· = .negative) _).mp hx
  exact (in_cells G fine _).mpr ⟨hc,.inr (.inr (.inr he))⟩

theorem dense_separation (hi : NearDense G t r I) (hr : 10 ≤ r)
    (hx : x ∈ I) (hy : y ∈ voidSide G t u) :
    8*G.q < torusMaxDist x y := by
  by_contra! hd
  have hf := inside_far hi hx hd (by omega)
  exact (Finset.mem_sdiff.mp hf).2
    (void_nonfull (void_nearby hy (by rw [Whitney.torusMaxDist_self]; omega)))

lemma void_outside (hx : x ∉ voidSide G t u) (hv : foot G x ∈ voids G t) :
    foot G x ∈ thick G (contour G t) 11 := by
  rw [voidSide,Low.translated,CellSurface.mem_shiftRegion,voidCore,
    mem_outerRegion_iff G.grid.positive G.grid.divides,not_not] at hx
  have hh := foot_near (G := G) (draw_dist u x)
  rw [Whitney.torusMaxDist_comm] at hh
  obtain ⟨z,hz,hn,hd⟩ := withinDist_step hh hx
  rw [void_rich] at hn
  rw [← base_corners] at hz
  exact Finset.mem_filter.mpr ⟨foot_center G x,void_front hv hz hn hd⟩

lemma layer_near (hi : NearDense G t r I) (hr : 10 ≤ r)
    (hx : x ∈ (I ∪ voidSide G t u)ᶜ) :
    foot G x ∈ thick G (contour G t) (r+2) := by
  obtain ⟨hx₁,hx₂⟩ := not_or.mp (mt Finset.mem_union.mpr (Finset.mem_compl.mp hx))
  have hc := foot_center G x
  have he (h : foot G x ∈ contour G t) : foot G x ∈ thick G (contour G t) (r+2) :=
    Finset.mem_filter.mpr ⟨hc,foot G x,h,by rw [Whitney.torusMaxDist_self]; omega⟩
  rcases in_some_class G t hc with hf|hm|ho|hv
  · obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp (outside_thick hi hx₁)
    obtain ⟨z,hz,hxz⟩ := near_border G hf hy (r+2) hxy
    refine Finset.mem_filter.mpr ⟨hc,z,?_,hxz⟩
    rcases Finset.mem_union.mp hz with h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    exact Finset.mem_union_right _ h
  · exact he (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  · exact he (Finset.mem_union_left _ (Finset.mem_union_right _ ho))
  obtain ⟨_,z,hz,hxz⟩ := Finset.mem_filter.mp (void_outside hx₂ hv)
  exact Finset.mem_filter.mpr ⟨hc,z,hz,hxz.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem layer_collar (hi : NearDense G t r I) (hr : 10 ≤ r) (hM : r+10 ≤ G.M)
    (hx : x ∈ (I ∪ voidSide G t u)ᶜ) (hd : torusMaxDist x y ≤ 10*G.q) :
    y ∈ collar G t := by
  obtain ⟨_,z,hz,hxz⟩ := Finset.mem_filter.mp (layer_near hi hr hx)
  refine Finset.mem_biUnion.mpr ⟨foot G y,Finset.mem_filter.mpr
    ⟨foot_center G y,z,hz,?_⟩,foot_mem G y⟩
  have hxy := foot_near (G := G) hd
  rw [Whitney.torusMaxDist_comm] at hxy
  refine (Whitney.torusMaxDist_triangle _ (foot G x) _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right G.q (by omega : r+10+2 ≤ G.M+2))
  rw [add_mul] at hxz
  rw [add_mul,add_mul]
  omega

theorem snapped_near {p l : ℕ} (hp : CellSurface.CellParams L p l) (hlq : 8*l ≤ G.q)
    {hq : 2 ≤ G.q} (h : 0 < (Exterior.law hq p l (inside G t r)).weight I) :
    NearDense G t r I :=
  Exterior.snapped_loc hp hlq (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) h

end FromZero.Leaf
