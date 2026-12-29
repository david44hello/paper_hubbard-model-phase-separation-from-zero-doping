-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Preserved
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

def edgePrice (f : Ensemble d L) (U : ℝ) (x : V d L) :=
  ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
    count f x + count f y + exchangeJ U * 13 else 0

lemma edgePrice_nn (f : Ensemble d L) (hu : 0 < U) (x : V d L) : 0 ≤ edgePrice f U x := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  refine Finset.sum_nonneg fun y _ => ite_nonneg ?_ le_rfl
  exact add_nonneg (add_nonneg (count_nn f _) (count_nn f _)) (by positivity)

lemma edges_abs (f : Ensemble d L) (hu : 0 < U) (x : V d L) :
    |f.avg (edges d U x)| ≤ edgePrice f U x := by
  rw [edges,show ((1:ℂ)/2) = ((1/2:ℝ):ℂ) by norm_num,avg_real,avg_sum,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/2| ≤ 1)).trans ?_
  unfold edgePrice
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  split
  · rename_i h
    exact avg_bond f hu h
  rename_i h
  simp [bondAt,h,avg_zero]

lemma portion_abs (f : Ensemble d L) (F : Family d L) (x : V d L) :
    |f.avg (portion F x)| ≤ weight 0 F :=
  (avg_abs f _).trans (portion_bound F x)

def loss (f : Ensemble d L) (U C : ℝ) (x : V d L) :=
  faceFactor d C * exchangeJ U + edgePrice f U x

lemma loss_nn (f : Ensemble d L) (hu : 0 < U) (hc : 0 < C) (x : V d L) :
    0 ≤ loss f U C x :=
  add_nonneg (mul_nonneg (faceFactor_pos d hc).le
    (div_nonneg (by norm_num) hu.le)) (edgePrice_nn f hu x)

lemma site_loss (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (h : Same A f g) (hx : x ∈ A) (μ : ℝ) :
    siteEnergy Z U μ f x ≤ siteEnergy Z U μ g x +
      polaronR d U ^ 2 * (loss f U C x + loss g U C x) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (portion_abs f Z.short x)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (portion_abs f Z.tail x)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (portion_abs g Z.short x)
  obtain ⟨h₇,h₈⟩ := abs_le.mp (portion_abs g Z.tail x)
  have ha := (abs_le.mp (edges_abs f hu x)).2
  have hb := (abs_le.mp (edges_abs g hu x)).1
  have hsize := potential_size hz hu hc he
  simp only [siteEnergy,starOp,avg_plus,loss]
  rw [h _ (Finset.singleton_subset_iff.mpr hx) _ (site_local d U μ x),← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [h₂,h₄,h₅,h₇,ha,hb,hsize]) (sq_nonneg _)

lemma region_loss (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (hr : 3 ≤ r) (hL : 2 ≤ L) (h : Same A f g) (μ : ℝ) :
    energy Z U μ f A ≤ energy Z U μ g A +
      polaronR d U ^ 2 * ∑ x ∈ Leaf.strip A r, (loss f U C x + loss g U C x) := by
  let fee (x : V d L) := loss f U C x + loss g U C x
  have hp (x) : 0 ≤ fee x := add_nonneg (loss_nn f hu hc _) (loss_nn g hu hc _)
  have he' (x) (hx : x ∈ A) :
      siteEnergy Z U μ f x ≤ siteEnergy Z U μ g x +
        polaronR d U ^ 2 * (if x ∈ Leaf.strip A r then fee x else 0) := by
    split
    · exact site_loss hz hu hc he h hx μ
    rename_i hn
    rw [mul_zero,add_zero,site_same hz hr h (outside_strip hL hx hn)]
  have hsum := Finset.sum_le_sum he'
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_mem] at hsum
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun z _ _ => hp z)) (sq_nonneg _)))

end FromZero.Patch
