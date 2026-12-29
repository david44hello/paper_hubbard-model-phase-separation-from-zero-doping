-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.InBlocks
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

def Legal (s : G.Record) :=
  ∀ i : Fin (G.k+1), ∀ x, s i x ≠ .none → x ∈ G.centers i ∧ permitted i (s i x)

def Siblings (s : G.Record) :=
  ∀ i : ℕ, ∀ hi : i+1 ≤ G.k, ∀ a ∈ G.centers (i+1),
    ∀ x ∈ G.centers i ∩ cube (G.sideAt (i+1)) a,
    ∀ y ∈ G.centers i ∩ cube (G.sideAt (i+1)) a,
      s ⟨i,by omega⟩ x ≠ .none → s ⟨i,by omega⟩ y ≠ .none

def Good (s : G.Record) :=
  Legal G s ∧ Siblings G s ∧
  ∀ a ∈ G.centers G.k, s ⟨G.k,by omega⟩ a ≠ .none

lemma not_none {i : ℕ} {m : Mark} (h : permitted i m) : m ≠ .none := by
  rintro rfl
  by_cases hi : i = 0 <;> simp [permitted,fine,hi] at h

lemma initial_good {s : G.Record}
    (hs : assign G (fun _ _ => .none) s G.k (G.centers G.k)) : Good G s := by
  refine ⟨?_,?_,?_⟩
  · intro i x hx
    have ha := hs i x
    split at ha
    · rename_i h
      rw [h.1]
      exact ⟨h.2,ha.2⟩
    · exact (hx ha).elim
  · intro i hi a ha x hx y hy h
    have he := hs ⟨i,by omega⟩ x
    have hne : i ≠ G.k := by omega
    simp only [hne,false_and,ite_false] at he
    exact (h he).elim
  · intro a ha
    have he := hs ⟨G.k,by omega⟩ a
    split at he
    · exact not_none he.2
    · rename_i h
      exact (h ⟨rfl,ha⟩).elim

lemma next_good {s t : G.Record} (hs : Good G s) (ht : advance G s t) : Good G t := by
  obtain ⟨j,a,hd,_,hA⟩ := ht
  obtain ⟨hj,hj',ha,_,_⟩ := hd.1
  have stay (i : Fin (G.k+1)) (x : V d L) (hx : s i x ≠ .none) : t i x ≠ .none := by
    have h := hA i x
    split at h
    · exact not_none h.2
    · rwa [h]
  refine ⟨?_,?_,fun x hx => stay _ _ (hs.2.2 x hx)⟩
  · intro i x hx
    have h := hA i x
    split at h
    · rename_i h'
      rw [h'.1]
      exact ⟨(Finset.mem_inter.mp h'.2).1,h.2⟩
    · rw [h] at hx ⊢
      exact hs.1 _ _ hx
  · intro i hi a' ha' x hx y hy h
    have hx' := hA ⟨i,by omega⟩ x
    split at hx'
    · rename_i h'
      have he : j = i+1 := by have : i = j-1 := h'.1; omega
      subst j
      have hx'' := (Finset.mem_inter.mp h'.2).2
      have h'₁ := eq_cornerOf_of_mem_cube (level_dvd G hi) ha hx''
      have h'₂ := eq_cornerOf_of_mem_cube (level_dvd G hi) ha' (Finset.mem_inter.mp hx).2
      have hsame := h'₁.trans h'₂.symm
      rw [← hsame] at hy
      have hy' := hA ⟨i,by omega⟩ y
      rw [ite_eq_left (show i = i+1-1 ∧ y ∈ G.centers (i+1-1) ∩ cube (G.sideAt (i+1)) a from
        ⟨rfl,hy⟩)] at hy'
      exact not_none hy'.2
    · rw [hx'] at h
      exact stay _ _ (hs.2.1 i hi a' ha' x hx y hy h)

lemma leaf_good {s : G.Record} (hs : s ∈ leaves G) : Good G s := by
  obtain ⟨t,ht,h⟩ := (Finset.mem_filter.mp hs).2.1
  clear hs
  induction h with
  | refl => exact initial_good G ht
  | tail _ step ih => exact next_good G ih step

theorem tag_legal {s : G.Record} (hs : s ∈ leaves G) {i : ℕ} {x : V d L}
    (ht : G.tag s i x ≠ .none) :
    i ≤ G.k ∧ x ∈ G.centers i ∧ permitted i (G.tag s i x) := by
  unfold Layout.tag at ht ⊢
  split at ht
  · rename_i hi
    rw [dite_eq_left hi]
    exact ⟨hi,(leaf_good G hs).1 _ _ ht⟩
  · exact (ht rfl).elim

theorem top_read {s : G.Record} (hs : s ∈ leaves G) {x : V d L}
    (hx : x ∈ G.centers G.k) : G.tag s G.k x ≠ .none := by
  simpa [Layout.tag] using (leaf_good G hs).2.2 x hx

theorem children_read {s : G.Record} (hs : s ∈ leaves G) {i : ℕ} {x : V d L}
    (hi : i+1 ≤ G.k) (hx : x ∈ G.centers (i+1))
    (he : G.expanded s (i+1) x) :
    ∀ y ∈ G.centers i, y ∈ cube (G.sideAt (i+1)) x → G.tag s i y ≠ .none := by
  obtain ⟨_,z,hz,hz',hn⟩ := he
  intro y hy hy'
  have hi' : i ≤ G.k := by omega
  simp only [Nat.add_sub_cancel, Layout.tag,dite_eq_left hi'] at hn ⊢
  exact (leaf_good G hs).2.1 i hi x hx z (Finset.mem_inter.mpr ⟨hz,hz'⟩) y
    (Finset.mem_inter.mpr ⟨hy,hy'⟩) hn

end FromZero
