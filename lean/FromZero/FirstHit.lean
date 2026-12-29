-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiberCompose
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {B S V₀ : Config A}
    {π τ π' τ' : Pairs A} {u v : Defect A}

omit [Fintype A] [DecidableEq A] in
lemma Keeps.incident (hk : Keeps B π' π) (hu : u ∉ B) (hv : v ∉ B)
    (he : incident π' u v) : incident π u v := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  rcases he with ⟨hi,hj,he⟩|⟨hj,hi,he⟩ <;> simp only at hi hj <;> subst i <;> subst j
  · exact Or.inl ⟨rfl,rfl,hk _ he hu hv⟩
  · exact Or.inr ⟨rfl,rfl,hk _ he hv hu⟩

lemma first_entry (hp : Keeps B π' π) (ht : Keeps B τ' τ)
    (hu : u ∉ B) (hv : v ∈ component π' τ' u) :
    (v ∉ B ∧ v ∈ component π τ u) ∨
      ∃ w ∈ component π τ u, w ∉ B ∧ (hits π' w B ∨ hits τ' w B) := by
  induction (mem_component_iff.mp hv) with
  | refl => exact Or.inl ⟨hu,self_mem_component⟩
  | @tail w z path edge ih =>
    rcases ih (mem_component_iff.mpr path) with ⟨hw,hc⟩|hh
    · by_cases hz : z ∈ B
      · right
        refine ⟨w,hc,hw,?_⟩
        rcases edge with he|he
        · exact Or.inl ⟨z,hz,he⟩
        · exact Or.inr ⟨z,hz,he⟩
      have he : linked π τ w z := edge.imp (hp.incident hw hz) (ht.incident hw hz)
      exact Or.inl ⟨hz,(mem_component_iff_of_linked he).mp hc⟩
    exact Or.inr hh

theorem first_hit (hd : Disjoint S B) (hp : Keeps B π' π) (ht : Keeps B τ' τ)
    (hh : ¬Disjoint (grow S V₀ π' τ') B) :
    ∃ u ∈ grow S V₀ π τ, u ∉ B ∧ (hits π' u B ∨ hits τ' u B) := by
  obtain ⟨v,hv,hb⟩ := Finset.not_disjoint_iff.mp hh
  have h : v ∈ (S \ V₀).biUnion (component π' τ') :=
    (Finset.mem_union.mp hv).resolve_left (Finset.disjoint_right.mp hd hb)
  obtain ⟨w,hw,hv⟩ := Finset.mem_biUnion.mp h
  have hn := Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hw).1
  obtain ⟨u,hu,hh⟩ := (first_entry hp ht hn hv).resolve_left (fun h => h.1 hb)
  exact ⟨u,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,hw,hu⟩),hh⟩

end FromZero.Match
