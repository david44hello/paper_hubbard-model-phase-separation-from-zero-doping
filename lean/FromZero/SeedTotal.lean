-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedCharges
public import FromZero.SeedProjection
public import FromZero.SeedLinear
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    {X : Config (V d L)} {π : Pairs (V d L)} {M : ℝ}

lemma projectedCost_nonneg (hs : s.bounded) (X : Config (V d L))
    (z : V d L) (π : Pairs (V d L)) : 0 ≤ projectedCost (d := d) s X z π := by
  have hw : ∀ x y, 0 ≤ (law (d := d) s).w x y :=
    fun x y => (kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg x y).le
  exact seed_allowance_nonneg (hs.2 z z).1 (singleCost_nonneg hs z)
    (pairCost_nonneg hs z) (fun u => penalty_nonneg hw u z X π) X π

lemma projectedCost_total (hs : s.bounded) (hm : GrowthBound (d := d) s M)
    (hπ : Valid X π) :
    (∑ z, projectedCost (d := d) s X z π) ≤
      (∑ z, s.base z) + M * (∑ x ∈ marks X π, (s.single x + s.base x)) +
        4*M * ∑ p ∈ π, s.pair p.1 p.2 := by
  conv_lhs => simp only [projectedCost,seedAllowance,Finset.sum_add_distrib]
  apply add_le_add
  · apply add_le_add le_rfl
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => sum_mark_cost hs hm hx
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp => sum_pair_cost hs hm hπ hp

def seedMean (s : Seeds (V d L)) (X : Config (V d L)) (z : V d L) :=
  mean (law (d := d) s) X false (projectedCost (d := d) s X z)

lemma seedMean_nonneg (hs : s.bounded) (X : Config (V d L)) (z : V d L) :
    0 ≤ seedMean (d := d) s X z := by
  have hw : ∀ x y, 0 < (law (d := d) s).w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  exact mean_nonnegative _ X (fun π => (weight_pos _ hw hs X false π).le) _
    (projectedCost_nonneg hs X z)

theorem total_seedMean (hs : s.bounded) (hm : GrowthBound (d := d) s M) (ha : allowed X) :
    let W := law (d := d) s
    (∑ z, seedMean (d := d) s X z) ≤
      (∑ z, s.base z) + M * count W X (fun x => s.single x + s.base x) +
        4*M * startMean W X (fun _ T => (doubles T).card) := by
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  have hz := partition_pos W hw hs ha false
  have h := mean_mono_valid W hw hs ha false
    (f := fun π => ∑ z, projectedCost (d := d) s X z π)
    (g := fun π => (∑ z, s.base z) + M * (∑ x ∈ marks X π, (s.single x + s.base x)) +
      4*M * ∑ p ∈ π, s.pair p.1 p.2) (fun π hπ => projectedCost_total hs hm hπ)
  rw [mean_sum,mean_add,mean_add,mean_const W hz,mean_mul,mean_mul] at h
  dsimp only
  rw [count_eq_mean,startMean_doubles]
  exact h

end FromZero.Match
