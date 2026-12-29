-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Seen
public import FromZero.SeedPaths
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X B : Config A} {π ρ P : Pairs A} {H : Finset A}
    {q : Bool} {w : Pairs A → ℝ}

def seedSignal (B : Config A) (q : Bool) (π ρ : Pairs A) (T : Config A) :=
  ∃ u ∈ B, u ∈ T ∧ (q = true → hits π u T ∨ hits ρ u T)

def firstSet (π ρ : Pairs A) (S : Config A) :=
  grow S ∅ (π.filter fun p => (true,p.2) ∉ S) ρ

theorem detected_start (hπ : Valid X π) (hρ : Valid X ρ) (hP : P ⊆ π)
    (hd : detects X B q w) (hn : w π ≠ w ρ)
    (h : ¬Disjoint (grow (B ∩ X) ∅ π ρ) (seedSet P H)) :
    seedSignal B q π ρ (firstSet π ρ (seedSet P H)) := by
  obtain ⟨x,hx,ht⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨u,hu,hc⟩ := (cluster_mem_grow _ _ _ _).mp hx
  have hsub : component π ρ u ⊆ firstSet π ρ (seedSet P H) := by
    rw [← component_eq_of_mem hc]
    exact seeded_component_subset_grow hπ hP ht
  refine ⟨u,(Finset.mem_inter.mp hu).1,hsub self_mem_component,fun hq => ?_⟩
  obtain ⟨v,hv⟩ := hd _ _ hπ hρ hn hq u hu
  have hs := hsub ((mem_component_iff_of_linked hv).mp self_mem_component)
  exact hv.imp (fun he => ⟨v,hs,he⟩) (fun he => ⟨v,hs,he⟩)

lemma focus_sets (W : Weights A) (hb : B ⊆ X) (hπ : Valid X π) (hρ : Valid X ρ) :
    let C := grow B ∅ π ρ
    let p := focus B π ρ
    let r := focus B ρ π
    grow B ∅ p r = C ∧ ClosedOn C π ∧ ClosedOn C p ∧ outerPart C π = outerPart C p := by
  have h := (outerSwap_law hb hρ hπ W false).2.2.1
  have he : grow B ∅ (focus B π ρ) (focus B ρ π) = grow B ∅ π ρ :=
    h.trans (cluster_grow_swap _ _ _ _)
  have hc (σ δ : Pairs A) : ClosedOn (grow B ∅ σ δ) σ := by
    intro v hv
    exact cluster_grow_closed B (Or.inl (Or.inl ⟨rfl,rfl,hv⟩))
  refine ⟨he,hc _ _,he ▸ hc _ _,?_⟩
  unfold outerPart focus outerSwap
  rw [cluster_grow_swap B ∅ ρ π]
  ext p
  by_cases hp : (false,p.1) ∈ grow B ∅ π ρ <;> simp [hp]

lemma seedSignal_move (W : Weights A) (X : Config A) (u : Defect A) :
    started W X (fun π ρ T => ind (seedSignal {u} true π ρ T)) =
      started W X (fun π ρ T => ind (touch u T π ρ)) := by
  apply congrArg (started W X)
  funext π ρ T
  apply congrArg ind
  apply propext
  constructor
  · rintro ⟨v,hv,hu,hh⟩
    rw [Finset.mem_singleton] at hv
    subst v
    exact ⟨hu,hh rfl⟩
  exact fun h => ⟨u,Finset.mem_singleton_self _,h.1,fun _ => h.2⟩

lemma seedSignal_add (W : Weights A) (X B : Config A) :
    started W X (fun π ρ T => ind (seedSignal B false π ρ T)) =
      started W X (fun _ _ T => ind (¬Disjoint T B)) := by
  apply congrArg (started W X)
  funext π ρ T
  apply congrArg ind
  apply propext
  rw [disjoint_comm]
  simp [seedSignal,Finset.not_disjoint_iff]

end FromZero.Match
