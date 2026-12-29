-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ConnectedPay
public import FromZero.ContourNear
public import FromZero.ContourReason
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}


lemma center_in_front (_hi : i ≤ G.k) (hx : x ∈ G.centers i) :
    G.baseSet i x ⊆ G.triple i x := by
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr
    ⟨hx,by rw [Whitney.torusMaxDist_self]; simp⟩,hy⟩

lemma has_sparse (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i) (hn : nonfull G t i x) :
    ∃ y ∈ G.baseSet i x, y ∈ N G t := by
  have hs : ¬G.baseSet i x ⊆ F G t := fun h =>
    hn.2 (all_full G hu hb ht hX hi hx hn.1 h)
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hs
  have hmem : y ∈ G.centers 0 := by
    rw [block_membership G hi hx] at hy
    rw [base_corners]
    exact (Finset.mem_filter.mp hy).1
  exact ⟨y,hy,by_contra fun h => hy' (Finset.mem_sdiff.mpr ⟨hmem,h⟩)⟩

theorem expanded_price (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i) (he : G.expanded t i x)
    (hv : ∃ y ∈ G.centers (i-1), y ∈ cube (G.sideAt i) x ∧ 1/2 ≤ u G U X (i-1) y) :
    1 ≤ pay G U t X (G.triple i x) := by
  have hsub := center_in_front G hi hx
  apply triple_paid G hu hi hx
  · rcases expanded_reason G ht hi hx he with hn|hn
    · obtain ⟨y,hy,hy'⟩ := has_sparse G hu hb ht hX hi hx
        (by simp [nonfull,hn] : nonfull G t i x)
      exact ⟨y,hsub hy,hy'⟩
    exact close_in_triple G hi hx hn
  obtain ⟨y,hy,hy',hv⟩ := hv
  have hj : i-1 ≤ G.k := by omega
  obtain ⟨z,hz,hz'⟩ := dense_witness G hu hb hX hj hy hv
  refine ⟨z,hsub ?_,hz'⟩
  rw [block_membership G hj hy] at hz
  rw [block_membership G hi hx]
  obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hm,
    (cube_subset_cube_iff (side_dvd G (Nat.sub_le i 1)) (level_dvd G hi) hx hy).mpr hy' hz⟩

end FromZero.Contours
