-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TripleBox
public import FromZero.ContourBox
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


lemma not_mixed_few (t : G.Record) (hx : x ∈ N G t)
    (hm : x ∉ mixed G t) : x ∈ few G t := by
  obtain ⟨ha,h⟩ := (in_cells G (s := t) fine x).mp hx
  have hne : ¬(G.tag t 0 x = .thin ∨ G.tag t 0 x = .high) :=
    fun h => hm ((in_cells G (s := t) (fun m => m = .thin ∨ m = .high) x).mpr ⟨ha,h⟩)
  rcases h with h|h|h|h
  · exact (hne (.inl h)).elim
  · exact (hne (.inr h)).elim
  · exact Finset.mem_union_left _ ((in_cells G (s := t) (· = .low) x).mpr ⟨ha,h⟩)
  exact Finset.mem_union_right _ ((in_cells G (s := t) (· = .negative) x).mpr ⟨ha,h⟩)

lemma no_transition (hu : 0 < U) {Q : SetOfSites d L} (hsub : Q ⊆ G.centers 0)
    (h : pay G U t X Q < 1) {y : V d L}
    (hx : x ∈ Q) (hy : y ∈ Q) (hd : torusMaxDist x y ≤ G.q)
    (hf : x ∈ F G t) : y ∈ F G t := by
  refine Finset.mem_sdiff.mpr ⟨hsub hy,?_⟩
  intro hN
  have hm : y ∉ mixed G t := fun hm => h.not_ge (mixed_paid G hu hy hm)
  exact h.not_ge (pair_paid G hu hx hf hy (not_mixed_few G t hN hm) hd)

lemma triple_paid (hu : 0 < U) (hi : i ≤ G.k) (hx : x ∈ G.centers i)
    (hN : ∃ y ∈ G.triple i x, y ∈ N G t)
    (hf : ∃ y ∈ G.triple i x, y ∈ F G t ∨ y ∈ mixed G t) :
    1 ≤ pay G U t X (G.triple i x) := by
  obtain ⟨m,o,_,ho,hbox⟩ := triple_box G hi hx
  rw [hbox] at hN hf ⊢
  obtain ⟨y,hy,hy'⟩ := hN
  obtain ⟨z,hz,hz'⟩ := hf
  rcases hz' with h|h
  · by_contra! hp
    have hsub : gridBox d L G.q m o ⊆ G.centers 0 := by
      rw [base_corners]
      exact gridBox_subset_corners G.grid.divides ho
    have hs (u) (hu' : u ∈ gridBox d L G.q m o) (v) (hv : v ∈ gridBox d L G.q m o)
        (hd : torusMaxDist u v ≤ G.q) : u ∈ F G t ↔ v ∈ F G t :=
      ⟨no_transition G hu hsub hp hu' hv hd,
        no_transition G hu hsub hp hv hu' (by rwa [Whitney.torusMaxDist_comm])⟩
    have h₁ := (reach_box G hz (· ∈ F G t) hs).mpr h
    have h₂ := (reach_box G hy (· ∈ F G t) hs).mp h₁
    exact (Finset.mem_sdiff.mp h₂).2 hy'
  exact mixed_paid G hu hz h

lemma dense_witness (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i) (hv : 1/2 ≤ u G U X i x) :
    ∃ y ∈ G.baseSet i x, y ∈ F G t ∨ y ∈ mixed G t := by
  by_contra! h
  have hp := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) d.toNat)
  have hpoint (y : V d L) (hy : y ∈ G.baseSet i x) :
      n G X 0 y < rhoStarConst d * G.scale U 0 ^ d.toNat * u G U X i x := by
    have hy' : y ∈ G.centers 0 := by
      rw [block_membership G hi hx] at hy
      rw [base_corners]
      exact (Finset.mem_filter.mp hy).1
    rcases in_some_class G t hy' with hf|hm|ho|hvoid
    · exact ((h y hy).1 hf).elim
    · exact ((h y hy).2 hm).elim
    · exact (div_lt_iff₀' hp).mp ((few_small G hb hX
        (Finset.mem_union_left _ ho)).trans_lt (by linarith only [hv]))
    exact (div_lt_iff₀' hp).mp ((few_small G hb hX
      (Finset.mem_union_right _ hvoid)).trans_lt (by linarith only [hv]))
  have hne : (G.baseSet i x).Nonempty := Finset.card_pos.mp (by
    rw [block_size G hi]; exact pow_pos (G.positive _) _)
  have hh := Finset.sum_lt_sum_of_nonempty hne hpoint
  rw [← n_subdivision,← base_mass G hu hi x] at hh
  exact lt_irrefl _ hh

end FromZero.Contours
