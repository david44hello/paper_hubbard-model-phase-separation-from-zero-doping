-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FreshGrowth
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X V₀ T : Config A} {π ρ : Pairs A} {u v : Defect A}

omit [Fintype A] [DecidableEq A] in
lemma ClosedOn.endpoints (hc : ClosedOn T π) (he : incident π u v) :
    u ∈ T ↔ v ∈ T := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  rcases he with ⟨hi,hj,h⟩|⟨hj,hi,h⟩ <;> simp only at hi hj <;> subst i <;> subst j
  · exact hc (x,y) h
  · exact (hc (y,x) h).symm

omit [Fintype A] in
lemma ClosedOn.inside (hc : ClosedOn T π) (he : incident π u v) (hu : u ∈ T) :
    incident (innerPart T π) u v := by
  have hv := (hc.endpoints he).mp hu
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  cases i <;> cases j <;> simp [incident,innerPart,hu,hv] at he ⊢ <;> assumption

omit [Fintype A] in
lemma ClosedOn.outside (hc : ClosedOn T π) (he : incident π u v) (hu : u ∉ T) :
    incident (outerPart T π) u v := by
  have hv := mt (hc.endpoints he).mpr hu
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  cases i <;> cases j <;> simp [incident,outerPart,hu,hv] at he ⊢ <;> assumption

lemma next_component (hπ : Valid (X \ V₀) π) (hρ : Valid (X \ V₀) ρ)
    (hc : ClosedOn T π) (h : ¬Disjoint (component π ρ u) T) (hu : u ∈ X \ V₀) :
    u ∈ grow T V₀ (outerPart T π) ρ := by
  obtain ⟨v,hv,ht⟩ := Finset.not_disjoint_iff.mp h
  have hy := component_subset hπ hρ hu hv
  have hstart : v ∈ T \ V₀ := Finset.mem_sdiff.mpr ⟨ht,(Finset.mem_sdiff.mp hy).2⟩
  have path := reverse_linked_path (mem_component_iff.mp hv)
  suffices ∃ a ∈ T \ V₀, u ∈ component (outerPart T π) ρ a from
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr this)
  clear hu hv h
  induction path with
  | refl => exact ⟨v,hstart,self_mem_component⟩
  | @tail w z _ h ih =>
    by_cases hz : z ∈ T
    · have hy : z ∈ X \ V₀ :=
        h.elim (incident_mem_right hπ) (incident_mem_right hρ)
      exact ⟨z,Finset.mem_sdiff.mpr ⟨hz,(Finset.mem_sdiff.mp hy).2⟩,self_mem_component⟩
    obtain ⟨a,ha,hw⟩ := ih
    have he : linked (outerPart T π) ρ w z :=
      h.imp (fun h => hc.outside h (mt (hc.endpoints h).mp hz)) id
    exact ⟨a,ha,(mem_component_iff_of_linked he).mp hw⟩

/-- The whole component of the specified defect is in the next step.
It suffices to sample the rest of the first matching. -/
lemma next_contains (hπ : Valid (X \ V₀) π) (hρ : Valid (X \ V₀) ρ)
    (hc : ClosedOn T π) (h : ¬Disjoint (component π ρ u) T) (hu : u ∈ X \ V₀) :
    component π ρ u ⊆ grow T V₀ (outerPart T π) ρ := by
  intro v hv
  have he : ¬Disjoint (component π ρ v) T := by rw [component_eq_of_mem hv]; exact h
  exact next_component hπ hρ hc he (component_subset hπ hρ hu hv)

theorem next_partner (hπ : Valid (X \ V₀) π) (hρ : Valid (X \ V₀) ρ)
    (hc : ClosedOn T π) (h : ¬Disjoint (component π ρ u) T) (hu : u ∈ X \ V₀)
    (hp : ∃ v, linked π ρ u v) :
    let U := grow T V₀ (outerPart T π) ρ
    u ∈ U ∧ (hits (innerPart T π) u U ∨ hits (outerPart T π) u U ∨ hits ρ u U) := by
  obtain ⟨v,hv⟩ := hp
  have hsub := next_contains hπ hρ hc h hu
  have hv' := hsub ((mem_component_iff_of_linked hv).mp self_mem_component)
  refine ⟨hsub self_mem_component,?_⟩
  rcases hv with hp|hp
  · by_cases he : u ∈ T
    · exact Or.inl ⟨v,hv',hc.inside hp he⟩
    exact Or.inr (.inl ⟨v,hv',hc.outside hp he⟩)
  exact Or.inr (.inr ⟨v,hv',hp⟩)

end FromZero.Match
