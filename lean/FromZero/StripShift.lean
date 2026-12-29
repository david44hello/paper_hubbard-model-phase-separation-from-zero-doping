-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.VoidRegion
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

open CellSurface

lemma rim_trans (u : V d L) (hx : x ∈ rim d I) :
    x + u ∈ rim d (shiftRegion I u) := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hf,ha⟩ := Finset.mem_filter.mp h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hf
  refine Finset.mem_image.mpr ⟨(x+u,y+u),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨by simpa using hx,by simpa using hy⟩,?_⟩,rfl⟩
  rcases ha with ⟨hne,j,hj⟩
  refine ⟨fun h => hne (add_right_cancel h),j,?_⟩
  dsimp only at hj ⊢
  rcases hj with h|h
  · left
    rw [h]
    abel
  right
  rw [h]
  abel

lemma strip_trans (u : V d L) (hx : x ∈ strip I r) :
    x+u ∈ strip (shiftRegion I u) r := by
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,y+u,?_,?_⟩
  · rw [← shiftRegion_compl]
    rcases Finset.mem_union.mp hy with h|h
    · exact Finset.mem_union_left _ (rim_trans u h)
    exact Finset.mem_union_right _ (rim_trans u h)
  rw [Whitney.torusMaxDist_add_right]
  exact hxy

lemma strip_shift (I : SetOfSites d L) (r : ℕ) (u : V d L) :
    strip (shiftRegion I u) r = shiftRegion (strip I r) u := by
  ext x
  rw [mem_shiftRegion]
  constructor
  · intro h
    have he : shiftRegion (shiftRegion I u) (-u) = I := by
      ext z
      simp
    simpa only [he,sub_eq_add_neg] using strip_trans (-u) h
  intro h
  simpa only [sub_add_cancel] using strip_trans u h

lemma strip_card (I : SetOfSites d L) (r : ℕ) (u : V d L) :
    (strip (shiftRegion I u) r).card = (strip I r).card := by
  rw [strip_shift,shiftRegion]
  exact Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

end FromZero.Leaf
