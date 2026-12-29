-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RegionEnergy
public import FromZero.FilledSide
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


lemma edge_lean (f : Ensemble d L) (U : ℝ) (x y : V d L) :
    polaronR d U ^ 2 * ((1/2:ℝ) * f.avg (bondAt d U x y)) ≤ Join.link f U x y := by
  unfold bondAt
  split
  · rename_i h
    rw [Join.link_eq f U h,avg_sub,avg_real]
    linarith only [mul_nonneg (sq_nonneg (polaronR d U))
      (add_nonneg (Join.avg_empty f x) (Join.avg_empty f y))]
  rename_i h
  simp [Join.link,h,avg_zero]

lemma leaving (hu : 0 < U) (hr : 1 ≤ r) (hL : 2 ≤ L)
    (f : Ensemble d L) (hx : x ∈ A) :
    (∑ y ∈ Finset.univ \ A, (1/2:ℝ) * f.avg (bondAt d U x y)) ≤
      if x ∈ Leaf.strip A r then edgePrice f U x else 0 := by
  split
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ \ A)) (f := fun y =>
        if (torusGraph d.toNat L).Adj x y then count f x + count f y + exchangeJ U * 13 else 0)
      (fun y _ _ => ite_nonneg (add_nonneg (add_nonneg (count_nn f x) (count_nn f y))
        (mul_nonneg (div_nonneg (by norm_num) hu.le) (by norm_num))) le_rfl))
    refine Finset.sum_le_sum fun y _ => ?_
    split
    · rename_i h
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/2| ≤ 1)).trans
          (avg_bond f hu h))
    rename_i h
    simp [bondAt,h,avg_zero]
  rename_i hn
  refine le_of_eq (Finset.sum_eq_zero fun y hy => ?_)
  have ha : ¬ (torusGraph d.toNat L).Adj x y :=
    fun h => (Finset.mem_sdiff.mp hy).2 (outside_strip hL hx hn y ((adj_max h).trans hr))
  simp [bondAt,ha,avg_zero]

lemma edge_cover (hu : 0 < U) (hr : 1 ≤ r) (hL : 2 ≤ L)
    (f : Ensemble d L) (A : SetOfSites d L) :
    polaronR d U ^ 2 * (∑ x ∈ A, f.avg (edges d U x)) ≤
      (∑ x ∈ A, ∑ y ∈ A, Join.link f U x y) +
        polaronR d U ^ 2 * ∑ x ∈ Leaf.strip A r, edgePrice f U x := by
  have h (x : V d L) (hx : x ∈ A) :
      polaronR d U ^ 2 * f.avg (edges d U x) ≤ (∑ y ∈ A, Join.link f U x y) +
        polaronR d U ^ 2 * (if x ∈ Leaf.strip A r then edgePrice f U x else 0) := by
    rw [edges,show ((1:ℂ)/2) = ((1/2:ℝ):ℂ) by norm_num,avg_real,avg_sum,Finset.mul_sum,
      ← Finset.sum_sdiff (Finset.subset_univ A),add_comm,mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (leaving hu hr hL f hx) (sq_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => edge_lean f U x y
  have he := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_ite_mem] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun x _ _ => edgePrice_nn f hu x)) (sq_nonneg _)))

end FromZero.Patch
