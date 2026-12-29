-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiberMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {B X : Config A} {π τ : Pairs A}

lemma balanced_marks_card (hd : Disjoint X B) (hb : (holes B).card = (doubles B).card)
    (hπ : Valid X π) (hτ : Valid (X ∪ B) τ) :
    (marks (X ∪ B) τ).card = (marks X π).card := by
  have he : holes (X ∪ B) = holes X ∪ holes B := by ext x; simp [holes]
  have hf : doubles (X ∪ B) = doubles X ∪ doubles B := by ext x; simp [doubles]
  have hh : Disjoint (holes X) (holes B) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp hd (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hdd : Disjoint (doubles X) (doubles B) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp hd (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have h := marks_card hτ
  rw [he,hf,Finset.card_union_of_disjoint hh,Finset.card_union_of_disjoint hdd] at h
  have := marks_card hπ
  omega

/-- A mark of the enlarged matching in the added set implies that some
old mark has acquired a partner from the added set. This holds for every
projection preserving the old pairs, without choosing a specific path. -/
theorem added_mark_hit (hd : Disjoint X B) (hb : (holes B).card = (doubles B).card)
    (hπ : Valid X π) (hτ : Valid (X ∪ B) τ) (hk : Keeps B τ π)
    {a : A} (ha : a ∈ marks (X ∪ B) τ) (hB : (false,a) ∈ B) :
    ∃ x ∈ marks X π, hits τ (false,x) B := by
  by_contra! hn
  have hsub : marks X π ⊆ marks (X ∪ B) τ := by
    intro x hx
    have hX : (false,x) ∈ X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    refine Finset.mem_sdiff.mpr ⟨by simp [holes,hX],?_⟩
    intro he
    obtain ⟨⟨x',y⟩,hp,rfl⟩ := Finset.mem_image.mp he
    have hy : (true,y) ∉ B := fun he => hn _ hx ⟨(true,y),he,Or.inl ⟨rfl,rfl,hp⟩⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr
      ⟨(x',y),hk _ hp (Finset.disjoint_left.mp hd hX) hy,rfl⟩)
  have he := Finset.eq_of_subset_of_card_le hsub (balanced_marks_card hd hb hπ hτ).le
  rw [← he] at ha
  exact Finset.disjoint_right.mp hd hB (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2

lemma old_hole_class (π : Pairs A) {x : A} (hx : (false,x) ∈ X) :
    x ∈ marks X π ∨ ∃ y, (x,y) ∈ π := by
  by_cases h : x ∈ π.image Prod.fst
  · obtain ⟨⟨v,y⟩,hp,rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨y,hp⟩
  exact Or.inl (Finset.mem_sdiff.mpr ⟨by simp [holes,hx],h⟩)

lemma old_double_class (hπ : Valid X π) {y : A} (hy : (true,y) ∈ X) :
    ∃ x, (x,y) ∈ π := by
  have h : y ∈ π.image Prod.snd := by rw [hπ.1]; simp [doubles,hy]
  obtain ⟨⟨x,v⟩,hp,rfl⟩ := Finset.mem_image.mp h
  exact ⟨x,hp⟩

end FromZero.Match
