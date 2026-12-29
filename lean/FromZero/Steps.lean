-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Discount
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

def reached (T : Config A) (π : Pairs A) :=
  (π.filter fun p => (true,p.2) ∈ T).image Prod.fst

lemma reached_le {X : Config A} {π : Pairs A} (hv : Valid X π) (T : Config A) :
    (reached T π).card ≤ (doubles T).card := by
  let E := π.filter fun p => (true,p.2) ∈ T
  have hin : Set.InjOn Prod.snd {p : A × A | p ∈ E} :=
    hv.2.2.1.mono fun p hp => (Finset.mem_filter.mp hp).1
  have hsub : E.image Prod.snd ⊆ doubles T := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hin] at hcard
  exact Finset.card_image_le.trans hcard

omit [Fintype A] in
lemma reaches {T : Config A} {π : Pairs A} {x : A} {v : Defect A}
    (h : incident π v (false,x)) (hv : v ∈ T) : x ∈ reached T π := by
  rcases v with ⟨b,y⟩
  rcases h with ⟨_,he,_⟩|⟨_,he,hp⟩
  · contradiction
  · change b = true at he
    subst b
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨hp,hv⟩,rfl⟩

/-- The last edge of any nonempty path from a starting defect charges its
new hole to a reached doublon in one of the two matchings. -/
theorem step_count {X S T : Config A} (hs : Step X S T) :
    (holes T).card ≤ (holes S).card + 2 * (doubles T).card := by
  obtain ⟨r,hr,he,π,τ,hπ,hτ,hT⟩ := hs
  have hsub : holes T ⊆ holes S ∪ (reached T π ∪ reached T τ) := by
    intro x hx
    apply Finset.mem_union.mpr
    have hx' := (Finset.mem_filter.mp hx).2
    rw [hT,grow] at hx'
    rcases Finset.mem_union.mp hx' with h|h
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨u,hu,hpath⟩ := Finset.mem_biUnion.mp h
    rcases Relation.ReflTransGen.cases_tail (Finset.mem_filter.mp hpath).2 with hs|⟨v,hv,hedge⟩
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm ▸ (Finset.mem_sdiff.mp hu).1⟩)
    have ht : v ∈ T := by
      rw [hT,grow]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩)
    exact .inr (Finset.mem_union.mpr (hedge.imp (fun h => reaches h ht) (fun h => reaches h ht)))
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (reached_le hπ T) (reached_le hτ T))) _

theorem step_telescope {X : Config A} (S : ℕ → Config A)
    (hs : ∀ j, Step X (S j) (S (j+1))) (j : ℕ) :
    (holes (S j)).card ≤ (holes (S 0)).card +
      2 * ∑ i ∈ Finset.range j, (doubles (S (i+1))).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,mul_add,← add_assoc]
    exact (step_count (hs j)).trans (Nat.add_le_add_right ih _)

theorem growth_bound (A : Type) [Fintype A] [DecidableEq A] : HolesBound A := by
  intro X _ S _ hs
  exact ⟨step_telescope S hs, discounted S (fun j => step_count (hs j))⟩

theorem holes_in_chain : FromZero.lemma_3_2 := fun d L _ => growth_bound (V d L)

end FromZero.Match
