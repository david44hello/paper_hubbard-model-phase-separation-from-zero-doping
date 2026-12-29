-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourSetup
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

/-- An assignment preserves every previously read label. -/
private lemma tag_eq_of_assign {s : G.Record} {j : ℕ} {A : SetOfSites d L}
    (hA : assign G s t j A) (hn : G.tag s i x ≠ .none) :
    G.tag t i x = G.tag s i x := by
  by_cases hi : i ≤ G.k
  · simp only [Layout.tag, dite_eq_left hi] at hn ⊢
    have h := hA ⟨i,Nat.lt_succ_of_le hi⟩ x
    split at h
    · exact (hn h.1).elim
    · exact h
  · simp [Layout.tag, hi]

/-- The reason for reading a parent persists through an assignment.
In the close case the same fine cell and distance witnesses suffice. -/
private lemma reason_of_assign {s : G.Record} {j : ℕ} {A : SetOfSites d L}
    (hA : assign G s t j A)
    (h : G.tag s i x = .neither ∨ close G s i x) :
    G.tag t i x = .neither ∨ close G t i x := by
  rcases h with hm | ⟨y,hy,hw⟩
  · have hn : G.tag s i x ≠ .none := by simp [hm]
    exact Or.inl ((tag_eq_of_assign G hA hn).trans hm)
  · obtain ⟨hc,hf⟩ := (in_cells G (s := s) fine y).mp hy
    have hn : G.tag s 0 y ≠ .none := by
      intro he
      simp [fine,he] at hf
    refine Or.inr ⟨y,?_,hw⟩
    refine (in_cells G (s := t) fine y).mpr ⟨hc,?_⟩
    rwa [tag_eq_of_assign G hA hn]

theorem expanded_reason (ht : t ∈ leaves G) (hi : i ≤ G.k) (hx : x ∈ G.centers i)
    (he : G.expanded t i x) :
    G.tag t i x = .neither ∨ close G t i x := by
  obtain ⟨hp,y,_,hy,hn⟩ := he
  have hle : i-1 ≤ G.k := by omega
  rw [Layout.tag, dite_eq_left hle] at hn
  obtain ⟨s,hs,hpath⟩ := (Finset.mem_filter.mp ht).2.1
  clear ht
  revert hn
  induction hpath with
  | refl =>
    intro hn
    -- The initial assignment reads only the top level.
    have h := hs ⟨i-1,Nat.lt_succ_of_le hle⟩ y
    split at h
    · rename_i hmem
      have : i-1 = G.k := hmem.1
      omega
    · exact (hn h).elim
  | tail _ step ih =>
    intro hn
    obtain ⟨j,a,hd,_,hA⟩ := step
    apply reason_of_assign G hA
    have h := hA ⟨i-1,Nat.lt_succ_of_le hle⟩ y
    split at h
    · -- The step reads this child, so its parent is uniquely determined.
      rename_i hmem
      have hj : 0 < j := hd.1.2.1
      have hji : j = i := by
        have : i-1 = j-1 := hmem.1
        omega
      subst j
      have ha : a ∈ G.centers i := hd.1.2.2.1
      have hya := (Finset.mem_inter.mp hmem.2).2
      have h₁ := eq_cornerOf_of_mem_cube (level_dvd G hi) ha hya
      have h₂ := eq_cornerOf_of_mem_cube (level_dvd G hi) hx hy
      have hax : a = x := h₁.trans h₂.symm
      rw [← hax]
      exact hd.2
    · -- The child was already read before this step.
      apply ih
      rwa [h] at hn

end FromZero.Contours
