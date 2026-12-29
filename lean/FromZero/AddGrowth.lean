-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GrowProperties
public import FromZero.StepProjection
public import FromZero.TiltCost
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

private lemma incident_union {A : Type} [DecidableEq A] (β π : Pairs A)
    (u v : Defect A) :
    incident (β ∪ π) u v ↔ incident β u v ∨ incident π u v := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  cases i <;> cases j <;> simp [incident]

/-- Adding a common matching on a disjoint configuration leaves the
growth unchanged. Every vertex of the original growth lies in X,
so no added edge is incident to it. -/
theorem grow_with_extra {A : Type} [Fintype A] [DecidableEq A] {X B : Config A}
    {R : Rule A} {π τ β : Pairs A} (hr : R.valid X) (hd : Disjoint X B)
    (hp : Valid (X \ R.S) π) (ht : Valid (X \ R.prior) τ) (hv : Valid B β) :
    grow R.S R.prior (β ∪ π) (β ∪ τ) = grow R.S R.prior π τ := by
  have hsub := (grow_properties hr hp ht).2.1
  refine grow_local R.S R.prior π τ (β ∪ π) (β ∪ τ) ?_ ?_
  · intro u hu v
    have hn : ¬incident β u v := fun h =>
      Finset.disjoint_left.mp hd (hsub hu) (incident_mem_right hv (Or.symm h))
    simp only [linked,incident_union,hn,false_or]
  exact fun _ hu _ h => grow_mem_of_linked hr hp ht h hu

/-- A disjoint balanced addition preserves validity of the rule
on both remaining configurations. -/
theorem rule_added {A : Type} [Fintype A] [DecidableEq A] {X B : Config A}
    {R : Rule A} (hr : R.valid X) (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card) : R.valid (X ∪ B) := by
  have hs := hd.mono_left hr.2.1
  refine ⟨hr.1,hr.2.1.trans Finset.subset_union_left,?_,?_⟩
  · rw [remove_before_union hs]
    exact allowed_union hr.2.2.1 (hd.mono_left Finset.sdiff_subset) hb
  rw [remove_before_union (hs.mono_left hr.1)]
  exact allowed_union hr.2.2.2 (hd.mono_left Finset.sdiff_subset) hb

end FromZero.Match
