-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalCovariance
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X B : Config A}
    {π τ σ ρ : Pairs A} {u : Defect A}

lemma outside_grow :
    u ∉ grow B ∅ π τ ↔ Disjoint (component π τ u) B := by
  simp only [grow,Finset.sdiff_empty,Finset.mem_union,Finset.mem_biUnion,not_or]
  constructor
  · rintro ⟨_,hn⟩
    apply Finset.disjoint_left.mpr
    intro v hv he
    apply hn
    refine ⟨v,he,?_⟩
    rw [component_eq_of_mem hv]
    exact self_mem_component
  intro hd
  refine ⟨fun hu => Finset.disjoint_left.mp hd self_mem_component hu,?_⟩
  rintro ⟨v,hv,he⟩
  exact Finset.disjoint_left.mp hd
    ((component_eq_of_mem he).symm ▸ (self_mem_component (π := π) (τ := τ) (u := v))) hv

def outsideMarks (X B : Config A) (π τ : Pairs A) (g : A → ℝ) :=
  ∑ x ∈ (marks X π).filter (fun x => (false,x) ∉ grow B ∅ π τ), g x

theorem outside_marks_swap (he : grow B ∅ σ ρ = grow B ∅ π τ)
    (hm : ∀ x, x ∈ marks X σ ↔ if (false,x) ∈ grow B ∅ π τ then
        x ∈ marks X π else x ∈ marks X τ) (g : A → ℝ) :
    outsideMarks X B σ ρ g = outsideMarks X B τ π g := by
  have h : grow B ∅ τ π = grow B ∅ π τ := by
    unfold grow
    rw [show component τ π = component π τ from funext (component_swap τ π)]
  unfold outsideMarks
  rw [he,h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  by_cases hx : (false,x) ∈ grow B ∅ π τ <;> simp [hm,hx]

theorem outside_marks_sub (X B : Config A) (π τ : Pairs A) (g : A → ℝ) :
    (∑ x ∈ marks X π, g x) -
        (∑ x ∈ marks X π, if Disjoint (component π τ (false,x)) B then 0 else g x) =
      outsideMarks X B π τ g := by
  rw [outsideMarks,Finset.sum_filter,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Disjoint (component π τ (false,x)) B <;> simp [outside_grow,h]

end FromZero.Match
