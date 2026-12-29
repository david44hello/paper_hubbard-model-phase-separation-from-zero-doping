-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedRest
public import FromZero.Changes
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-! # AddedConditional.lean

The conditional matching law for a balanced addition in Lemma 3.1(c).
-/

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A matching on a balanced configuration leaves no single marks.
Its pairs alone recover the entire configuration. -/
lemma seedSet_balanced {B : Config A} {β : Pairs A}
    (hb : (holes B).card = (doubles B).card) (hv : Valid B β) :
    seedSet β ∅ = B := by
  have hm : marks B β = ∅ := by
    apply Finset.card_eq_zero.mp
    have hc := marks_card hv
    omega
  have he := seedSet_marks hv
  rw [hm] at he
  exact he

/-- Joining with a fixed matching on a balanced subset gives a bijection
from complementary matchings to matchings containing all the fixed pairs.
The inverse removes those pairs. -/
lemma sum_matching_extensions {Y B : Config A} (hB : B ⊆ Y)
    (hb : (holes B).card = (doubles B).card) {β : Pairs A} (hv : Valid B β)
    (F : Pairs A → ℝ) :
    (∑ τ ∈ (matchings Y).filter (fun τ => β ⊆ τ), F τ) =
      ∑ π ∈ matchings (Y \ B), F (β ∪ π) := by
  have he := seedSet_balanced hb hv
  symm
  refine Finset.sum_nbij' (fun π => β ∪ π) (fun τ => τ \ β)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro π hp
    have hπ : Valid (Y \ B) π := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨?_,Finset.subset_union_left⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,valid_seed_union hB hv hπ⟩
  · intro τ ht
    obtain ⟨ht',hβ⟩ := Finset.mem_filter.mp ht
    have hτ : Valid Y τ := (Finset.mem_filter.mp ht').2
    have hr := valid_seed_rest hτ hβ (Finset.empty_subset (marks Y τ))
    rw [he] at hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
  · intro π hp
    have hπ : Valid (Y \ B) π := (Finset.mem_filter.mp hp).2
    exact Finset.union_sdiff_cancel_left (seed_pairs_disjoint hv hπ)
  · intro τ ht
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp ht).2

variable (W : Weights A)

/-- For either tilt, both products in the matching weight split over
the two complementary configurations. -/
lemma weight_matching_extension {Y B : Config A} (hB : B ⊆ Y)
    {β π : Pairs A} (hv : Valid B β) (hπ : Valid (Y \ B) π) (t : Bool) :
    weight W Y t (β ∪ π) = weight W B t β * weight W (Y \ B) t π := by
  have hd := seed_pairs_disjoint hv hπ
  have hm := seed_marks_disjoint Y B β π
  unfold weight
  rw [marks_seed_union hB hv hπ,Finset.prod_union hd,Finset.prod_union hm]
  ring

/-- Restricting the expectation to extensions of a fixed matching
extracts its weight and leaves the complementary weighted sum. -/
lemma mean_matching_extension {Y B : Config A} (hB : B ⊆ Y)
    (hb : (holes B).card = (doubles B).card) {β : Pairs A} (hv : Valid B β)
    (t : Bool) (f : Pairs A → ℝ) :
    mean W Y t (fun τ => ind (β ⊆ τ) * f (τ \ β)) =
      (weight W B t β *
        ∑ π ∈ matchings (Y \ B), weight W (Y \ B) t π * f π) /
        partition W Y t := by
  rw [mean]
  refine congrArg (· / partition W Y t) ?_
  calc
    _ = ∑ τ ∈ (matchings Y).filter (fun τ => β ⊆ τ),
        weight W Y t τ * f (τ \ β) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : β ⊆ τ <;> simp [ind,h]
    _ = _ := by
      rw [sum_matching_extensions hB hb hv,Finset.mul_sum]
      refine Finset.sum_congr rfl fun π hp => ?_
      have hπ : Valid (Y \ B) π := (Finset.mem_filter.mp hp).2
      rw [Finset.union_sdiff_cancel_left (seed_pairs_disjoint hv hπ),
        weight_matching_extension W hB hv hπ t,mul_assoc]

/-- The probability of containing a prescribed matching on the added
defects is its weight times the ratio of the partition functions. -/
theorem extension_probability {X B : Config A} (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card) {β : Pairs A} (hv : Valid B β)
    (t : Bool) :
    mean W (X ∪ B) t (fun τ => ind (β ⊆ τ)) =
      weight W B t β * partition W X t / partition W (X ∪ B) t := by
  have hB : B ⊆ X ∪ B := Finset.subset_union_right
  simpa only [mul_one,Finset.union_sdiff_cancel_right hd,partition] using
    mean_matching_extension W hB hb hv t (fun _ => 1)

/-- Lemma 3.1(c). Given the prescribed matching on the balanced addition,
the remaining pairs have exactly the matching law on the original
configuration, with the same tilt. -/
theorem conditioned_extension (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {X B : Config A} (ha : allowed X) (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card) {β : Pairs A} (hv : Valid B β)
    (t : Bool) (f : Pairs A → ℝ) :
    mean W (X ∪ B) t (fun τ => ind (β ⊆ τ) * f (τ \ β)) =
    mean W (X ∪ B) t (fun τ => ind (β ⊆ τ)) * mean W X t f := by
  have hB : B ⊆ X ∪ B := Finset.subset_union_right
  have hz := partition_pos W hw hs ha t
  have hsum : partition W X t * mean W X t f =
      ∑ π ∈ matchings X, weight W X t π * f π := by
    rw [mul_comm,mean,div_mul_cancel₀ _ hz.ne']
  rw [mean_matching_extension W hB hb hv t f,
    Finset.union_sdiff_cancel_right hd,extension_probability W hd hb hv t,
    div_mul_eq_mul_div,mul_assoc (weight W B t β),hsum]

end Match

end FromZero
