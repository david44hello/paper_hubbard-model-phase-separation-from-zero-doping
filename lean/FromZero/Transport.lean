-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Cleaning
public import FromZero.Partition
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match
variable {A : Type} [Fintype A] [DecidableEq A]

theorem decomposed {X : Config A} {π : Pairs A} (hv : Valid X π) (g : A → ℝ) :
    (∑ x ∈ holes X, g x) - (∑ y ∈ doubles X, g y) =
      (∑ x ∈ marks X π, g x) + ∑ p ∈ π, (g p.1 - g p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have e1 : ∑ y ∈ doubles X, g y = ∑ p ∈ π, g p.2 := by
    rw [← h1]
    exact Finset.sum_image (fun a ha b hb h => h3 ha hb h)
  have e2 : ∑ x ∈ π.image Prod.fst, g x = ∑ p ∈ π, g p.1 :=
    Finset.sum_image (fun a ha b hb h => h4 ha hb h)
  have e3 : ∑ x ∈ marks X π, g x + ∑ x ∈ π.image Prod.fst, g x = ∑ x ∈ holes X, g x :=
    Finset.sum_sdiff h2
  rw [Finset.sum_sub_distrib]
  linarith

private lemma transport_weight_nonneg (W : Weights A) (X : Config A)
    (hweight : ∀ x y, 0 ≤ W.w x y) (π : Pairs A) : 0 ≤ weight W X false π := by
  unfold FromZero.Match.weight
  refine mul_nonneg (Finset.prod_nonneg fun p _ => ?_) (Finset.prod_nonneg fun x _ => ?_)
  · rw [ite_eq_right Bool.false_ne_true, mul_one]
    exact hweight p.1 p.2
  · rw [ite_eq_right Bool.false_ne_true]
    exact zero_le_one

theorem mean_discrepancy (W : Weights A) (X : Config A)
    (hweight : ∀ x y, 0 ≤ W.w x y) (hpos : 0 < partition W X false) (g : A → ℝ) :
    |(∑ x ∈ holes X, g x) - (∑ y ∈ doubles X, g y) - count W X g| ≤
      mean W X false (fun π => ∑ p ∈ π, |g p.1 - g p.2|) := by
  have key : (∑ x ∈ holes X, g x) - (∑ y ∈ doubles X, g y) - count W X g =
      (∑ π ∈ matchings X, weight W X false π * ∑ p ∈ π, (g p.1 - g p.2)) /
        partition W X false := by
    rw [count_eq_mean, mean, eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']
    have hD : ((∑ x ∈ holes X, g x) - ∑ y ∈ doubles X, g y) * partition W X false =
        ∑ π ∈ matchings X, weight W X false π *
          ((∑ x ∈ holes X, g x) - ∑ y ∈ doubles X, g y) := by
      unfold FromZero.Match.partition
      rw [mul_comm, Finset.sum_mul]
    rw [hD, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π hπ => ?_
    have hv : Valid X π := by
      unfold FromZero.Match.matchings at hπ
      exact (Finset.mem_filter.mp hπ).2
    rw [decomposed hv g]
    ring
  rw [key, abs_div, abs_of_pos hpos]
  unfold FromZero.Match.mean
  refine div_le_div_of_nonneg_right ?_ hpos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [abs_mul, abs_of_nonneg (transport_weight_nonneg W X hweight π)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (transport_weight_nonneg W X hweight π)

end FromZero
