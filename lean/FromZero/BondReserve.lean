-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiniteShare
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

open Spin Coherent
variable {D₀ : Setup} {m p b η : ℝ} {s : V d L}

def doublePrice (U : ℝ) (f : Ensemble d L) (x : V d L) :=
  polaronR d U ^ 2 * f.avg (doubleOp x)

def bondReserve (U : ℝ) (f : Ensemble d L) (x : V d L) :=
  ∑ y, max (-Join.link f U x y) 0

lemma doublePrice_nn (U : ℝ) (f : Ensemble d L) (x : V d L) :
    0 ≤ doublePrice U f x := mul_nonneg (sq_nonneg _) (Join.avg_double _ _)

lemma reserve_nn (U : ℝ) (f : Ensemble d L) (x : V d L) : 0 ≤ bondReserve U f x :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma moved_reserve (U : ℝ) (f : Ensemble d L) (s x : V d L) :
    bondReserve U (moved f s) x = bondReserve U f (s+x) := by
  rw [bondReserve,bondReserve,← Equiv.sum_comp (Equiv.addLeft s)
    (fun y => max (-Join.link f U (s+x) y) 0)]
  exact Finset.sum_congr rfl fun y _ => by rw [moved_link]; rfl

lemma reserve_sum (hu : 0 < U) (hl : 3 ≤ L) (f : Ensemble d L) :
    (∑ x, bondReserve U f x) ≤ 4 * (d.toNat:ℝ) *
      ((∑ x, doublePrice U f x) + 13 * volume d U L) := by
  let R := polaronR d U
  let w := fun x => doublePrice U f x + 13 / R ^ d.toNat
  have hr : 0 < R := HubbardSurface.polaronR_pos d hu
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hn (x) : 0 ≤ w x := add_nonneg (doublePrice_nn _ _ _) (by positivity)
  have he : ∑ x, w x = (∑ x, doublePrice U f x) + 13 * volume d U L := by
    simp only [w,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,sites_card,volume,R]
    ring
  rw [← he]
  refine le_trans ?_ (Join.neighbor_both hl Finset.univ w hn)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split
  · rename_i ha
    refine max_le ?_ (add_nonneg (hn x) (hn y))
    have hk := Join.kinetic f ha.ne
    rw [Join.count_eq,Join.count_eq] at hk
    have hs := mul_le_mul_of_nonneg_left (abs_le.mp (Join.singlet_bound f x y)).2 hj.le
    have h : -(f.avg (bondHopD x y) + f.avg (emptyOp x) + f.avg (emptyOp y) -
        exchangeJ U * f.avg (singletOp x y)) ≤
        f.avg (doubleOp x) + f.avg (doubleOp y) + exchangeJ U * 13 := by
      linarith only [hk,hs]
    rw [Join.link_eq _ _ ha]
    unfold w doublePrice R
    rw [← Join.scaled_volume d hu]
    have hxx := doublePrice_nn U f x
    have hyy := doublePrice_nn U f y
    unfold doublePrice at hxx hyy
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (polaronR d U)),
      hxx,hyy,mul_nonneg (sq_nonneg (polaronR d U)) hj.le]
  rename_i hn'
  simp [Join.link,hn']

lemma border_reserve (U : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :
    (∑ x ∈ A, ∑ y ∈ A, Join.link f U x y) - (∑ x ∈ A, ∑ y, Join.link f U x y) ≤
    ∑ x ∈ Join.border (d := d) A, bondReserve U f x := by
  have he (x) : (∑ y ∈ A, Join.link f U x y) - (∑ y, Join.link f U x y) =
      ∑ y ∈ Aᶜ, -Join.link f U x y := by
    rw [← Finset.sum_add_sum_compl A (Join.link f U x),Finset.sum_neg_distrib]
    ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [he]
  let B := Join.border (d := d) A
  have hs : A ∩ B ⊆ B := Finset.inter_subset_right
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => reserve_nn U f x))
  rw [← Finset.filter_mem_eq_inter,Finset.sum_filter]
  refine Finset.sum_le_sum fun x hx => ?_
  split
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Aᶜ)
      (f := fun y => max (-Join.link f U x y) 0) (fun _ _ _ => le_max_right _ _))
    exact Finset.sum_le_sum fun _ _ => le_max_left _ _
  rename_i h
  refine (Finset.sum_eq_zero fun y hy => ?_).le
  rw [Join.link_off _ _ _ _ (fun ha =>
    h (Join.inside_border hx (Finset.mem_compl.mp hy) ha)),neg_zero]

end FromZero.Patch
