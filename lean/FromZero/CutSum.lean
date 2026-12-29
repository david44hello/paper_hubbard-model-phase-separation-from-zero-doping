-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CutCost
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

lemma strip_step (hx : x ∈ Leaf.strip A r)
    (ha : (torusGraph d.toNat L).Adj x y) : y ∈ Leaf.strip A (r+1) := by
  obtain ⟨_,z,hz,hxz⟩ := Finset.mem_filter.mp hx
  have hxy := adj_max ha
  have hzx := Nat.cast_le (α := ℝ) |>.mp hxz
  rw [Whitney.torusMaxDist_comm] at hxy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,Nat.cast_le.mpr ?_⟩
  exact (Whitney.torusMaxDist_triangle y x z).trans (by omega)

lemma degree_cost (x : V d L) {k : ℝ} (hk : 0 ≤ k) :
    ∑ y : V d L, (if (torusGraph d.toNat L).Adj x y then k else 0) ≤
      (2 * (d.toNat:ℝ)) * k := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast torus_degLe d.toNat L x) hk

lemma outside_cost (f : Ensemble d L) (A : SetOfSites d L) (r : ℕ) :
    (∑ x ∈ Leaf.strip A r, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y then count f y else 0) ≤
      2*(d.toNat:ℝ) * ∑ y ∈ Leaf.strip A (r+1), count f y := by
  rw [Finset.sum_comm,Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Leaf.strip A (r+1))) (f := fun y =>
    ∑ x ∈ Leaf.strip A r, if (torusGraph d.toNat L).Adj x y then count f y else 0) ?_]
  · refine Finset.sum_le_sum fun y _ => ?_
    simp_rw [show ∀ x, (torusGraph d.toNat L).Adj x y ↔ (torusGraph d.toNat L).Adj y x from
      fun x => ⟨fun h => h.symm,fun h => h.symm⟩]
    refine le_trans ?_ (degree_cost y (count_nn f y))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => ite_nonneg (count_nn f y) le_rfl)
  intro y _ hn
  refine Finset.sum_eq_zero fun x hx => ite_eq_right ?_
  exact fun h => hn (strip_step hx h)

lemma strip_mono (A : SetOfSites d L) (r : ℕ) :
    Leaf.strip A r ⊆ Leaf.strip A (r+1) := by
  intro x hx
  obtain ⟨_,z,hz,hxz⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,hxz.trans (Nat.cast_le.mpr (Nat.le_succ _))⟩

lemma edges_sum (f : Ensemble d L) (A : SetOfSites d L) (r : ℕ) (hu : 0 < U) :
    ∑ x ∈ Leaf.strip A r, edgePrice f U x ≤
      4 * (d.toNat:ℝ) * (∑ x ∈ Leaf.strip A (r+1), count f x) +
      26 * (d.toNat:ℝ) * exchangeJ U * (Leaf.strip A r).card := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have he (x : V d L) : edgePrice f U x ≤
      2 * (d.toNat:ℝ) * (count f x + exchangeJ U * 13) +
        ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then count f y else 0 := by
    refine le_trans ?_ (add_le_add
      (degree_cost x (add_nonneg (count_nn f x) (by positivity : 0 ≤ exchangeJ U * 13))) le_rfl)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    split <;> ring_nf <;> exact le_rfl
  have h := Finset.sum_le_sum (s := Leaf.strip A r) (fun x _ => he x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul] at h
  have hn := Finset.sum_le_sum_of_subset_of_nonneg (strip_mono A r)
    (fun x _ _ => count_nn f x)
  linarith only [h,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) d.toNat),
    outside_cost f A r]

def surfaceRate (d : Dim) (C : ℝ) := faceFactor d C + 26*d.toNat

lemma loss_sum (f : Ensemble d L) (A : SetOfSites d L) (r : ℕ) (hu : 0 < U) (C : ℝ) :
    ∑ x ∈ Leaf.strip A r, loss f U C x ≤
      surfaceRate d C * exchangeJ U * (Leaf.strip A r).card +
      4 * (d.toNat:ℝ) * (∑ x ∈ Leaf.strip A (r+1), count f x) := by
  rw [show (∑ x ∈ Leaf.strip A r, loss f U C x) =
    ∑ x ∈ Leaf.strip A r, (faceFactor d C * exchangeJ U + edgePrice f U x) from rfl,
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,surfaceRate]
  linarith only [edges_sum f A r hu]

end FromZero.Patch
