-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiberMeasure
public import FromZero.PairSum
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {B X Y S V₀ : Config A} {z : A} {K : ℝ} {t t' : Bool}
    {F G : Pairs A → Pairs A}

omit [Fintype A] in
lemma filtered_le (T B : Config A) (f : Defect A → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ u ∈ T.filter (· ∉ B), f u) ≤ ∑ u ∈ T, f u :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => hf u

theorem projected_pair (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hk : 0 ≤ K)
    (hF : Projection W X B t z K F) (hG : Projection W Y B t' z K G)
    (hd : Disjoint S B) (V₀ : Config A)
    (π : Pairs A) (hπ : π ∈ matchings X) (τ : Pairs A) (hτ : τ ∈ matchings Y) :
    (∑ p ∈ fiber (X ∪ B) F π, ∑ q ∈ fiber (Y ∪ B) G τ,
      massAt W (X ∪ B) t p * massAt W (Y ∪ B) t' q *
        ind (¬Disjoint (grow S V₀ p q) B)) ≤
      K^2 * (massAt W X t π * massAt W Y t' τ) *
        ∑ u ∈ grow S V₀ π τ, (penalty W u z X π + penalty W u z Y τ) := by
  have hw₀ := fun x y => (hw x y).le
  have hm := massAt_nonneg hw hs
  have hp := fun u => penalty_nonneg (W := W) hw₀ u z X π
  have hq := fun u => penalty_nonneg (W := W) hw₀ u z Y τ
  have ht := (hF.2.2 π hπ)
  have ht' := (hG.2.2 τ hτ)
  have he : K^2 * (massAt W X t π * massAt W Y t' τ) =
      K * massAt W X t π * (K * massAt W Y t' τ) := by ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (filtered_le _ B _ (fun u => add_nonneg (hp u) (hq u)))
    (mul_nonneg (mul_nonneg hk (hm _ _ _)) (mul_nonneg hk (hm _ _ _))))
  refine pair_union_estimate (P := fun p u => hits p u B) (Q := fun q u => hits q u B)
    (hm _ _ ) (hm _ _) (mul_nonneg hk (hm _ _ _)) (mul_nonneg hk (hm _ _ _))
    hp hq ht.1 ht'.1 (fun u hu => ht.2 u (Finset.mem_filter.mp hu).2)
    (fun u hu => ht'.2 u (Finset.mem_filter.mp hu).2) ?_
  intro p h₁ q h₂ hh
  obtain ⟨hp,ep⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hq,eq⟩ := Finset.mem_filter.mp h₂
  have hkp : Keeps B p π := ep ▸ hF.2.1 p hp
  have hkq : Keeps B q τ := eq ▸ hG.2.1 q hq
  obtain ⟨u,hu,hb,hit⟩ := first_hit hd hkp hkq hh
  exact ⟨u,Finset.mem_filter.mpr ⟨hu,hb⟩,hit⟩

end FromZero.Match
