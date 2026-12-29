-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RegionEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}


variable {I S : SetOfSites d L}

lemma side_of_local (h : Restore.Gap (d := d) I A) (hl : Local F)
    (hs : S ⊆ I ∪ A) (hn : F S ≠ 0) : S ⊆ I ∨ S ⊆ A := by
  have hc := (hl S).1 hn
  by_contra hh
  obtain ⟨x,hx,hxa⟩ := Finset.not_subset.mp (not_or.mp hh).2
  obtain ⟨y,hy,hyi⟩ := Finset.not_subset.mp (not_or.mp hh).1
  obtain ⟨p,_⟩ := hc.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  exact h.no_walk hs p ((Finset.mem_union.mp (hs hx)).resolve_right hxa) hyi

lemma term_side (hz : Z.good U C ε r) (h : Restore.Gap (d := d) I A) (hs : S ⊆ I ∪ A)
    (hn : termPrice Z U f S ≠ 0) : S ⊆ I ∨ S ⊆ A := by
  by_cases h₁ : Z.short S = 0
  · exact side_of_local h hz.2.2.2.1 hs (fun h₂ => hn (by simp [termPrice,h₁,h₂,avg_zero]))
  exact side_of_local h hz.1 hs h₁

lemma term_split (hz : Z.good U C ε r) (h : Restore.Gap (d := d) I A) (f : Ensemble d L) :
    (∑ S ∈ (Finset.univ : SetOfSites d L).powerset, termPrice Z U f S) =
      (∑ S ∈ I.powerset, termPrice Z U f S) + (∑ S ∈ A.powerset, termPrice Z U f S) +
        touches Z U f (I ∪ A)ᶜ := by
  have he (T : SetOfSites d L) :
      T.powerset = Finset.univ.filter (fun S => S ⊆ T) := by ext; simp
  rw [show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp,
    he I,he A,Finset.sum_filter,Finset.sum_filter,touches,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hn : termPrice Z U f S = 0
  · simp [hn]
  have hd : Disjoint S (I ∪ A)ᶜ ↔ S ⊆ I ∪ A := by
    simp only [Finset.disjoint_left,Finset.mem_compl,not_not,Finset.subset_iff]
  have hne : ¬ (S ⊆ I ∧ S ⊆ A) := by
    rintro ⟨hi,ha⟩
    have hs : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      Finset.disjoint_left.mp h.disjoint (hi hx) (ha hx)
    exact hn (by simp [hs,termPrice,hz.1.zero,hz.2.2.2.1.zero,avg_zero])
  have hu : S ⊆ I ∪ A ↔ S ⊆ I ∨ S ⊆ A := ⟨fun hs => term_side hz h hs hn,
    fun hh => hh.elim (fun hi => hi.trans Finset.subset_union_left)
      (fun ha => ha.trans Finset.subset_union_right)⟩
  simp only [hd,hu]
  by_cases hi : S ⊆ I <;> by_cases ha : S ⊆ A <;> simp [hi,ha] at hne ⊢

theorem split_layer (hz : Z.good U C ε r) (hu : 0 < U) (hL : 3 ≤ L)
    (h : Restore.Gap (d := d) I A) (μ : ℝ) (f : Ensemble d L) :
    energy Z U μ f Finset.univ = box Z U μ f I + box Z U μ f A +
      layerEnergy Z U μ f (I ∪ A)ᶜ := by
  have ha := Finset.sum_add_sum_compl (I ∪ A) (Join.atom f U (background d U) μ 0)
  rw [Finset.sum_union h.disjoint] at ha
  rw [← box_total hz hu hL,box,box,box,layerEnergy,term_split hz h,h.divide_links,← ha]
  ring

end FromZero.Patch
