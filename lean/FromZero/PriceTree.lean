-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TreeMass
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {s u v : G.Record} {j : ℕ} {A : SetOfSites d L}

def batch (s : G.Record) (j : ℕ) (A : SetOfSites d L) :=
  Finset.univ.filter fun u => assign G s u j A

def pending (s : G.Record) (j : ℕ) (A : SetOfSites d L) :=
  j ≤ G.k ∧ A ⊆ G.centers j ∧ ∀ x ∈ A, G.tag s j x = .none

def arrived (s : G.Record) :=
  ∃ t, assign G (fun _ _ => .none) t G.k (G.centers G.k) ∧
    Relation.ReflTransGen (advance G) t s

def below (s : G.Record) :=
  (leaves G).filter (Relation.ReflTransGen (advance G) s)

lemma batch_mem : u ∈ batch G s j A ↔ assign G s u j A := by simp [batch]

lemma can_read (hs : ¬ doneReading s) :
    ∃ j A, pending G s j A ∧ A.Nonempty ∧
      ∀ t, advance G s t ↔ t ∈ batch G s j A := by
  obtain ⟨i,a,hd,hmin⟩ := first_due hs
  obtain ⟨hi,hp,hc,_,hn⟩ := hd.1
  let B := G.centers (i-1) ∩ cube (G.sideAt i) a
  have hm : a ∈ B := Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j =>
      (side_dvd G (Nat.sub_le i 1)).trans ((Finset.mem_filter.mp hc).2 j)⟩,
      self_mem_cube (side_pos G i) a⟩
  refine ⟨i-1,B,⟨by omega,Finset.inter_subset_left,?_⟩,⟨a,hm⟩,?_⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    by_contra ht
    exact hn ⟨hp,x,hx,hx',ht⟩
  · intro t
    rw [batch_mem]
    constructor
    · rintro ⟨k,y,hk,h',ha⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (G.ordered ((hmin k y hk).antisymm (h' i a hd)))
      exact ha
    · exact fun ha => ⟨i,a,hd,hmin,ha⟩

lemma shrinks (hj : j ≤ G.k) (hn : A.Nonempty) (ha : assign G s u j A) :
    (unread G u).card < (unread G s).card := by
  obtain ⟨x,hx⟩ := hn
  refine Finset.card_lt_card ⟨?_,?_⟩
  · intro p hp
    have h := ha p.1 p.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    split at h
    · exact h.1
    · exact h.symm.trans (Finset.mem_filter.mp hp).2
  · let i : Fin (G.k+1) := ⟨j,by omega⟩
    have h := ha i x
    rw [ite_eq_left (show i.val = j ∧ x ∈ A from ⟨rfl,hx⟩)] at h
    intro he
    have hv : (i,x) ∈ unread G s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩
    exact not_none h.2 (Finset.mem_filter.mp (he hv)).2

lemma branches_disjoint :
    (batch G s j A : Set G.Record).PairwiseDisjoint (below G) := by
  intro u hu v hv hne
  refine Finset.disjoint_left.mpr fun r hr hr' => ?_
  have ha : agrees G r r := fun _ _ _ => rfl
  exact hne ((assign_unique ((batch_mem G).mp hu)
    (path_agrees (Finset.mem_filter.mp hr).2 ha)).trans
      (assign_unique ((batch_mem G).mp hv)
        (path_agrees (Finset.mem_filter.mp hr').2 ha)).symm)

lemma fold_price (f : G.Record → ℝ) (hf : ∀ s j A, pending G s j A →
    ∑ u ∈ batch G s j A, f u ≤ f s)
    {s : G.Record} (hs : arrived G s) : ∑ u ∈ below G s, f u ≤ f s := by
  by_cases hd : doneReading s
  · have he : below G s = {s} := by
      ext t
      rw [below,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · intro ht
        rcases ht.2.cases_head with e|⟨u,hu,_⟩
        · exact e.symm
        · exact (no_step hd hu).elim
      · rintro rfl
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hd⟩,.refl⟩
    rw [he,Finset.sum_singleton]
  obtain ⟨j,A,hp,hn,ha⟩ := can_read G hd
  have he : below G s = (batch G s j A).biUnion (below G) := by
    ext t
    simp only [below,Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨hl,hr⟩
      rcases hr.cases_head with e|⟨u,hu,hut⟩
      · subst t
        exact (hd (Finset.mem_filter.mp hl).2.2).elim
      · exact ⟨u,(ha _).mp hu,hl,hut⟩
    · rintro ⟨u,hu,hl,hut⟩
      exact ⟨hl,.head ((ha _).mpr hu) hut⟩
  rw [he,Finset.sum_biUnion (branches_disjoint G)]
  refine (Finset.sum_le_sum fun u hu => ?_).trans (hf s j A hp)
  have h' : arrived G u := by
    obtain ⟨v,hv,hvs⟩ := hs
    exact ⟨v,hv,hvs.tail ((ha u).mpr hu)⟩
  exact fold_price f hf h'
termination_by (unread G s).card
decreasing_by exact shrinks G hp.1 hn ((batch_mem G).mp hu)

theorem price_tree (f : G.Record → ℝ) (hf : ∀ s j A, pending G s j A →
    ∑ u ∈ batch G s j A, f u ≤ f s) :
    ∑ s ∈ leaves G, f s ≤ f (fun _ _ => .none) := by
  let s : G.Record := fun _ _ => .none
  have he : leaves G = (batch G s G.k (G.centers G.k)).biUnion (below G) := by
    ext r
    rw [Finset.mem_biUnion]
    constructor
    · intro hl
      obtain ⟨u,hu,hr⟩ := (Finset.mem_filter.mp hl).2.1
      exact ⟨u,(batch_mem G).mpr hu,Finset.mem_filter.mpr ⟨hl,hr⟩⟩
    · rintro ⟨_,_,hr⟩
      exact (Finset.mem_filter.mp hr).1
  have hp : pending G s G.k (G.centers G.k) := ⟨le_rfl,Finset.Subset.refl _,
    fun _ _ => by simp [Layout.tag,s]⟩
  rw [he,Finset.sum_biUnion (branches_disjoint G)]
  refine (Finset.sum_le_sum fun t ht => ?_).trans (hf _ _ _ hp)
  exact fold_price G f hf ⟨t,(batch_mem G).mp ht,.refl⟩

end FromZero.Record
