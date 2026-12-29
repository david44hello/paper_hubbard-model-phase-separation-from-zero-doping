-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ClusterSwap
public import FromZero.SeedPaths
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X : Config A}
    {R : Rule A} {π τ : Pairs A}

/-- Every linked edge ends in the configuration outside the prior set.
By symmetry the same holds for its starting vertex. -/
private lemma grow_linked_mem_sdiff (hr : R.valid X)
    (hp : Valid (X \ R.S) π) (ht : Valid (X \ R.prior) τ)
    {u v : Defect A} (h : linked π τ u v) :
    v ∈ X \ R.prior := by
  rcases h with h|h
  · obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp (incident_mem_right hp h)
    exact Finset.mem_sdiff.mpr ⟨hv,fun hu => hn (hr.1 hu)⟩
  · exact incident_mem_right ht h

/-- Every component starting in the current set stays inside X,
even though the two matchings have different domains. -/
private lemma grow_component_subset (hr : R.valid X)
    (hp : Valid (X \ R.S) π) (ht : Valid (X \ R.prior) τ)
    {u : Defect A} (hu : u ∈ R.S) :
    component π τ u ⊆ X := by
  intro v hv
  rw [mem_component_iff] at hv
  induction hv with
  | refl => exact hr.2.1 hu
  | tail _ he _ =>
    exact (Finset.mem_sdiff.mp (grow_linked_mem_sdiff hr hp ht he)).1

/-- A vertex of the growth with an incident edge belongs to a
component started outside the prior set. Such a component contains
the other endpoint of the edge as well. -/
lemma grow_mem_of_linked (hr : R.valid X)
    (hp : Valid (X \ R.S) π) (ht : Valid (X \ R.prior) τ)
    {u v : Defect A} (h : linked π τ u v)
    (hu : u ∈ grow R.S R.prior π τ) :
    v ∈ grow R.S R.prior π τ := by
  have hw : ∃ w ∈ R.S \ R.prior, u ∈ component π τ w := by
    rcases Finset.mem_union.mp hu with hs|hc
    · have hn := (Finset.mem_sdiff.mp
        (grow_linked_mem_sdiff hr hp ht (linked_symm h))).2
      exact ⟨u,Finset.mem_sdiff.mpr ⟨hs,hn⟩,self_mem_component⟩
    · exact Finset.mem_biUnion.mp hc
  obtain ⟨w,hw,hwu⟩ := hw
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨w,hw,(mem_component_iff_of_linked h).mp hwu⟩)

theorem grow_properties (hr : R.valid X) (hp : Valid (X \ R.S) π)
    (ht : Valid (X \ R.prior) τ) :
    let T := grow R.S R.prior π τ
    R.S ⊆ T ∧ T ⊆ X ∧
    (∀ p ∈ π, (false,p.1) ∈ T ↔ (true,p.2) ∈ T) ∧
    (∀ p ∈ τ, (false,p.1) ∈ T ↔ (true,p.2) ∈ T) ∧
    (∀ i, (R.next T i).valid X) := by
  intro T
  have hST : R.S ⊆ T := by
    intro u hu
    exact Finset.mem_union_left _ hu
  have hTX : T ⊆ X := by
    intro v hv
    rcases Finset.mem_union.mp hv with hs|hc
    · exact hr.2.1 hs
    · obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.mp hc
      exact grow_component_subset hr hp ht (Finset.mem_sdiff.mp hu).1 hv
  have hprior : R.prior ⊆ T := by
    intro u hu
    exact hST (hr.1 hu)
  have hclosed {u v : Defect A} (h : linked π τ u v) :
      u ∈ T ↔ v ∈ T :=
    ⟨grow_mem_of_linked hr hp ht h,
      grow_mem_of_linked hr hp ht (linked_symm h)⟩
  have ha : allowed (X \ T) := allowed_sdiff_grow hp R.prior τ
  refine ⟨hST,hTX,?_,?_,?_⟩
  · intro p h
    apply hclosed
    exact .inl (.inl ⟨rfl,rfl,h⟩)
  · intro p h
    apply hclosed
    exact .inr (.inl ⟨rfl,rfl,h⟩)
  · intro i
    cases i
    · exact ⟨hST,hTX,ha,hr.2.2.1⟩
    · exact ⟨hprior,hTX,ha,hr.2.2.2⟩

omit [DecidableEq A] in
/-- Transfer paths to another pair of matchings while keeping every
visited vertex in the set where the step comparison is available. -/
private lemma component_subset_of_local_steps
    {B : Config A} {π' τ' : Pairs A} {u : Defect A}
    (hu : u ∈ B)
    (hs : ∀ v ∈ B, ∀ w, linked π τ v w → w ∈ B ∧ linked π' τ' v w) :
    component π τ u ⊆ component π' τ' u := by
  have reach {v : Defect A}
      (h : Relation.ReflTransGen (linked π τ) u v) :
      v ∈ B ∧ v ∈ component π' τ' u := by
    induction h with
    | refl => exact ⟨hu,self_mem_component⟩
    | tail _ he ih =>
      obtain ⟨hw,he'⟩ := hs _ ih.1 _ he
      exact ⟨hw,(mem_component_iff_of_linked he').mp ih.2⟩
  intro v hv
  exact (reach (mem_component_iff.mp hv)).2

theorem grow_local (S V₀ : Config A) (π τ π' τ' : Pairs A)
    (he : ∀ u ∈ grow S V₀ π τ, ∀ v, linked π τ u v ↔ linked π' τ' u v)
    (hc : ∀ u ∈ grow S V₀ π τ, ∀ v, linked π τ u v → v ∈ grow S V₀ π τ) :
    grow S V₀ π' τ' = grow S V₀ π τ := by
  have hcomp (u : Defect A) (hu : u ∈ S \ V₀) :
      component π' τ' u = component π τ u := by
    have huT : u ∈ grow S V₀ π τ :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mp hu).1
    apply Finset.Subset.antisymm
    · apply component_subset_of_local_steps huT
      intro v hv w h
      have h' := (he v hv w).mpr h
      exact ⟨hc v hv w h',h'⟩
    · apply component_subset_of_local_steps huT
      intro v hv w h
      exact ⟨hc v hv w h,(he v hv w).mp h⟩
  unfold grow
  refine congrArg (fun B : Config A => S ∪ B) ?_
  exact Finset.biUnion_congr rfl hcomp

end FromZero.Match
