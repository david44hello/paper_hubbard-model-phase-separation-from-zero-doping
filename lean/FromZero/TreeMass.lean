-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TagMass
public import FromZero.Completion
public import FromZero.Reduction
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
namespace Record
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    (U b c₅ : ℝ) (X : Occupation d L)

lemma complete_of_nonzero {t : G.Record}
    (ht : totalWeight G (chance G U b c₅ X) t ≠ 0) : complete G t := by
  intro i x hx
  by_contra hp
  apply ht
  unfold totalWeight
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
  simp [chance,hx,hp]

lemma fixed_weight (s t : G.Record) :
    totalWeight G (fixTag G U b c₅ X s) t =
      if agrees G t s then totalWeight G (chance G U b c₅ X) t else 0 := by
  split
  · rename_i h
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro x _
    exact ite_eq_right (fun h' => h'.2 (h i x h'.1))
  · rename_i h
    unfold agrees at h
    push Not at h
    obtain ⟨i,x,hn,he⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    exact ite_eq_left ⟨hn,he⟩

lemma unique_weight (t : G.Record) :
    ∑ s ∈ leaves G, totalWeight G (fixTag G U b c₅ X s) t =
      totalWeight G (chance G U b c₅ X) t := by
  simp_rw [fixed_weight]
  by_cases h : totalWeight G (chance G U b c₅ X) t = 0
  · simp [h]
  obtain ⟨s,hs,ha⟩ := leaf_exists (complete_of_nonzero G U b c₅ X h)
  rw [Finset.sum_eq_single_of_mem s hs,ite_eq_left ha]
  intro s' hs' hn
  exact ite_eq_right (fun h' => hn (leaf_unique hs' hs h' ha))

theorem normalized :
    ∑ s ∈ leaves G, (amp G U b c₅ s X)^2 = 1 := by
  have h (s : G.Record) (hs : s ∈ leaves G) :=
    (total_fixed G U b c₅ X (leaf_good G hs).1).symm
  rw [Finset.sum_congr rfl h,Finset.sum_comm]
  simp_rw [unique_weight]
  exact total_one G U b c₅ X

end Record

/-- Every complete choice of labels contributes to exactly one leaf. -/
theorem mass_law (d : Dim) : MassLaw d := fun _ _ G U b c₅ X =>
  Record.normalized G U b c₅ X

end FromZero
