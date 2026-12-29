-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadRule
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Whitney
namespace Record
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

def agrees (t s : G.Record) := ∀ i x, s i x ≠ .none → s i x = t i x

def complete (t : G.Record) :=
  ∀ i : Fin (G.k+1), ∀ x ∈ G.centers i, permitted i (t i x)

def fill (t s : G.Record) (j : ℕ) (A : SetOfSites d L) : G.Record :=
  fun i x => if i.val = j ∧ x ∈ A then t i x else s i x

def unread (s : G.Record) :=
  (Finset.univ : Finset (Fin (G.k+1) × V d L)).filter fun p => s p.1 p.2 = .none

variable {G} {t s u v : G.Record} {j : ℕ} {A : SetOfSites d L}

lemma fill_agrees (h : agrees G t s) : agrees G t (fill G t s j A) := by
  intro i x hn
  unfold fill at hn ⊢
  split at hn <;> rename_i he
  · rw [ite_eq_left he]
  · rw [ite_eq_right he]
    exact h i x hn

lemma fill_assign (ht : complete G t) (ha : A ⊆ G.centers j)
    (hs : ∀ i : Fin (G.k+1), i.val = j → ∀ x ∈ A, s i x = .none) :
    assign G s (fill G t s j A) j A := by
  intro i x
  unfold fill
  split
  · rename_i h
    have he := ht i x (by rw [h.1]; exact ha h.2)
    exact ⟨hs i h.1 x h.2,h.1 ▸ he⟩
  · rfl

lemma assign_agrees (ha : assign G s u j A) (hu : agrees G t u) :
    agrees G t s := by
  intro i x hn
  have h := ha i x
  split at h
  · exact (hn h.1).elim
  · exact (h.symm.trans (hu i x (by rwa [h])))

lemma assign_unique (ha : assign G s u j A) (hu : agrees G t u) :
    u = fill G t s j A := by
  funext i x
  have h := ha i x
  unfold fill
  split at h
  · rename_i h'
    rw [ite_eq_left h']
    exact hu i x (not_none h.2)
  · rename_i h'
    rw [ite_eq_right h']
    exact h

lemma path_agrees (h : Relation.ReflTransGen (advance G) s u)
    (hu : agrees G t u) : agrees G t s := by
  induction h with
  | refl => exact hu
  | tail _ he ih =>
    obtain ⟨_,_,_,_,ha⟩ := he
    exact ih (assign_agrees ha hu)

lemma path_step_unique (hu : advance G s u) (hv : advance G s v)
    (htu : agrees G t u) (htv : agrees G t v) : u = v := by
  obtain ⟨i,x,hi,hle,ha⟩ := hu
  obtain ⟨j,y,hj,hge,hb⟩ := hv
  have he := G.ordered ((hle j y hj).antisymm (hge i x hi))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact (assign_unique ha htu).trans (assign_unique hb htv).symm

def doneReading (s : G.Record) := ∀ i x, ¬ due G s i x

lemma no_step (hs : doneReading s) (h : advance G s u) : False := by
  obtain ⟨i,x,hi,_⟩ := h
  exact hs i x hi

lemma finish_unique (hu : Relation.ReflTransGen (advance G) s u)
    (hv : Relation.ReflTransGen (advance G) s v) (du : doneReading u) (dv : doneReading v)
    (htu : agrees G t u) (htv : agrees G t v) : u = v := by
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases hv.cases_head with h|⟨_,hs,_⟩
    · exact h
    · exact (no_step du hs).elim
  | head hstep htail ih =>
    rcases hv.cases_head with he|⟨w,hw,hw'⟩
    · subst v
      exact (no_step dv hstep).elim
    · have he := path_step_unique hstep hw (path_agrees htail htu) (path_agrees hw' htv)
      subst w
      exact ih hw'

lemma leaf_unique (hs : s ∈ leaves G) (hu : u ∈ leaves G)
    (hts : agrees G t s) (htu : agrees G t u) : s = u := by
  obtain ⟨⟨v,ha,hv⟩,hd⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨⟨w,hb,hw⟩,he⟩ := (Finset.mem_filter.mp hu).2
  have h := (assign_unique ha (path_agrees hv hts)).trans
    (assign_unique hb (path_agrees hw htu)).symm
  subst w
  exact finish_unique hv hw hd he hts htu

lemma first_due (h : ¬ doneReading s) :
    ∃ i a, due G s i a ∧ ∀ j x, due G s j x → G.order (i,a) ≤ G.order (j,x) := by
  unfold doneReading at h
  push Not at h
  let P := (Finset.univ : Finset (Fin (G.k+1) × V d L)).filter
    (fun p => due G s p.1 p.2)
  obtain ⟨i,a,ha⟩ := h
  have hp : P.Nonempty :=
    ⟨(⟨i,Nat.lt_succ_of_le ha.1.1⟩,a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image P (fun p => G.order (p.1,p.2)) hp
  refine ⟨p.1,p.2,(Finset.mem_filter.mp hp).2,fun j x hx => ?_⟩
  exact hmin (⟨j,Nat.lt_succ_of_le hx.1.1⟩,x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)

lemma next_exists (ht : complete G t) (ha : agrees G t s) (h : ¬ doneReading s) :
    ∃ u, advance G s u ∧ agrees G t u ∧ (unread G u).card < (unread G s).card := by
  obtain ⟨i,a,hd,hmin⟩ := first_due h
  let A := G.centers (i-1) ∩ cube (G.sideAt i) a
  obtain ⟨hi,hpos,hc,_,hclosed⟩ := hd.1
  have hfree (k : Fin (G.k+1)) (he : k.val = i-1) (x : V d L) (hx : x ∈ A) :
      s k x = .none := by
    by_contra hn
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    apply hclosed
    refine ⟨hpos,x,hx,hx',?_⟩
    rw [← he, Layout.tag, dite_eq_left (show k.val ≤ G.k by omega)]
    exact hn
  let u := fill G t s (i-1) A
  have hass : assign G s u (i-1) A := fill_assign ht Finset.inter_subset_left hfree
  refine ⟨u,⟨i,a,hd,hmin,hass⟩,fill_agrees ha,Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro p hp
    have he := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have hn := hass p.1 p.2
    split at hn
    · exact hn.1
    · exact hn.symm.trans he
  · have hdiv := side_dvd G (Nat.sub_le i 1)
    have hmem : a ∈ A := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j =>
        hdiv.trans ((Finset.mem_filter.mp hc).2 j)⟩, self_mem_cube (side_pos G i) a⟩
    let k : Fin (G.k+1) := ⟨i-1,by omega⟩
    intro hsub
    have he := (Finset.mem_filter.mp (hsub (show (k,a) ∈ unread G s from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfree k rfl a hmem⟩))).2
    have hh := hass k a
    rw [ite_eq_left (show k.val = i-1 ∧ a ∈ A from ⟨rfl,hmem⟩)] at hh
    exact not_none hh.2 he

lemma finish_exists (ht : complete G t) {s : G.Record} (ha : agrees G t s) :
    ∃ u, Relation.ReflTransGen (advance G) s u ∧ doneReading u ∧ agrees G t u := by
  by_cases h : doneReading s
  · exact ⟨s,.refl,h,ha⟩
  obtain ⟨v,hv,ha',hsmall⟩ := next_exists ht ha h
  obtain ⟨u,hu,hd,hau⟩ := finish_exists ht ha'
  exact ⟨u,hu.head hv,hd,hau⟩
termination_by (unread G s).card

theorem leaf_exists (ht : complete G t) : ∃ s ∈ leaves G, agrees G t s := by
  let s : G.Record := fun _ _ => .none
  let u := fill G t s G.k (G.centers G.k)
  have ha : agrees G t s := fun _ _ h => (h rfl).elim
  obtain ⟨w,hw,hd,hwa⟩ := finish_exists ht (show agrees G t u from fill_agrees ha)
  exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨u,fill_assign ht (Finset.Subset.refl _) (fun _ _ _ _ => rfl),hw⟩,hd⟩,hwa⟩

end Record

end FromZero
