-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StripDefect
public import FromZero.SparseTotal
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


open Whitney

lemma contour_neighbor (hx : x ∈ contour G t) :
    ∃ y ∈ N G t, torusMaxDist x y ≤ G.q := by
  have h (z : V d L) (hz : z ∈ mixed G t ∪ occupied G t ∪ voids G t) : z ∈ N G t := by
    unfold N
    unfold mixed occupied voids at hz
    simp only [in_cells,Finset.mem_union,Labels.fine] at hz ⊢
    tauto
  rcases Finset.mem_union.mp hx with hm|hp
  · exact ⟨x,h x (Finset.mem_union_left _ hm),by simp⟩
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hp
  refine ⟨y,h y ?_,hxy⟩
  rcases Finset.mem_union.mp hy with ho|hv
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ ho)
  exact Finset.mem_union_right _ hv

lemma fringe_near (hx : x ∈ fringe G t) : x ∈ thick G (N G t) (G.M+3) := by
  obtain ⟨hc,z,hz,hxz⟩ := Finset.mem_filter.mp hx
  obtain ⟨y,hy,hzy⟩ := contour_neighbor hz
  exact Finset.mem_filter.mpr ⟨hc,y,hy,(Whitney.torusMaxDist_triangle x z y).trans
    (by rw [add_mul] at hxz ⊢; omega)⟩

lemma collar_near (G : Layout d L) (t : G.Record) :
    collar G t ⊆ zone (N G t) ((G.M+4)*G.q) := by
  intro z hz
  obtain ⟨x,hx,hzx⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp (fringe_near hx)
  have hd := torusMaxDist_lt_of_mem_cube G.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) hzx (self_mem_cube G.grid.positive x)
  exact in_zone.mpr ⟨y,hy,(Whitney.torusMaxDist_triangle z x y).trans
    (by rw [add_mul] at hxy ⊢; omega)⟩

def bandCost (d : Dim) (m : ℕ) (s : ℝ) : ℝ :=
  countFactor d * (s ^ d.toNat)^2 +
    (2*(3*((m:ℝ)+6))+1)^d.toNat * (3*(rhoStarConst d * s^d.toNat))

theorem band_mass (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0) (ha : allowed (defects (d := d) X)) :
    ∑ z ∈ collar G t, realProb d X z ≤
      bandCost d G.M (G.scale U 0) * P G U t X +
      2 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c t X := by
  let w := 3*(G.M+6)
  have hn : N G t ⊆ zone (N G t) 0 := fun z hz => in_zone.mpr ⟨z,hz,by simp⟩
  have hh := near_mass G hu hb ht hX (collar_near G t) hn
    (R := w*1*G.q) (by unfold w; exact le_of_eq (by ring))
  have hf := zone_bound G hu t X (w := w) (r := 1)
    (B := zone (N G t) (w*1*G.q)) (Finset.Subset.refl _) le_rfl
  have hw : (w:ℝ) = 3*((G.M:ℝ)+6) := by simp [w]
  rw [Nat.cast_one,one_pow,hw] at hf
  have h := mul_le_mul_of_nonneg_right hf (densityCap_pos G hu).le
  have hs := sparse_total G hu hb hg.2.2.2.1 hX ha
  unfold densityCap at h
  unfold sparseMass at hs
  unfold bandCost
  linarith only [hs,h,hh]

end FromZero.Leaf
