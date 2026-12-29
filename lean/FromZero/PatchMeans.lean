-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PatchFloor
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

lemma avg_plus (f : Ensemble d L) (P Q : Op d L) :
    f.avg (P+Q) = f.avg P + f.avg Q := by
  simp only [Ensemble.avg,Spin.expect_add,Finset.sum_add_distrib]

lemma avg_sub (f : Ensemble d L) (P Q : Op d L) :
    f.avg (P-Q) = f.avg P - f.avg Q := by
  simp only [Ensemble.avg,expect,LinearMap.sub_apply,inner_sub_right,Complex.sub_re,
    Finset.sum_sub_distrib]

lemma avg_real (f : Ensemble d L) (a : ℝ) (P : Op d L) :
    f.avg ((a:ℂ) • P) = a * f.avg P := by
  simp only [Ensemble.avg,expect,LinearMap.smul_apply,inner_smul_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum]

lemma avg_zero (f : Ensemble d L) : f.avg 0 = 0 := by simp [Ensemble.avg,expect]

def count (f : Ensemble d L) (x : V d L) := f.avg (emptyOp x) + f.avg (doubleOp x)

lemma count_nn (f : Ensemble d L) (x : V d L) : 0 ≤ count f x :=
  add_nonneg (Finset.sum_nonneg fun i _ => emptyOp_expect_nonneg _ (f.v i))
    (Finset.sum_nonneg fun i _ => doubleOp_expect_nonneg _ (f.v i))

lemma count_sum (f : Ensemble d L) (A : SetOfSites d L) :
    ∑ x ∈ A, count f x = f.avg (localVacancies A + localDoublons A) := by
  rw [avg_plus,localVacancies,localDoublons,avg_sum,avg_sum,← Finset.sum_add_distrib]
  rfl

lemma avg_abs (f : Ensemble d L) (Q : Op d L) :
    |f.avg Q| ≤ onorm (d := d) Q := by
  have h (ψ : Vec d L) : |expect Q ψ| ≤ onorm (d := d) Q * ‖ψ‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ψ (Q ψ)).trans ?_)
    exact (mul_le_mul_of_nonneg_left ((LinearMap.toContinuousLinearMap Q).le_opNorm ψ)
      (norm_nonneg ψ)).trans_eq (by unfold onorm; ring)
  unfold Ensemble.avg
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => h (f.v i)).trans_eq ?_)
  rw [← Finset.mul_sum,f.unit,mul_one]

lemma hopping_bound (f : Ensemble d L) (h : x ≠ y) :
    |f.avg (bondHopD (d := d) x y)| ≤ count f x + count f y := by
  have hh (b : ℝ) := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    ExactHubbard.Leaf.weighted_hopping (d := d) h (f.v i) 1 b
  have h₁ := hh 1
  have h₂ := hh (-1)
  simp only [one_mul,one_pow,neg_sq,neg_neg,Finset.sum_add_distrib,← Finset.mul_sum]
    at h₁ h₂
  unfold count Ensemble.avg
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

lemma singlet_bound (f : Ensemble d L) (x y : V d L) :
    |f.avg (singletOp x y)| ≤ 13 :=
  (avg_abs f _).trans (Pair.singlet_size (d := d) x y)

lemma avg_bond (f : Ensemble d L) (hu : 0 < U) (ha : (torusGraph d.toNat L).Adj x y) :
    |f.avg (bondAt d U x y)| ≤ count f x + count f y + exchangeJ U * 13 := by
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hu
  rw [bondAt,ite_eq_left ha,avg_sub,avg_real]
  refine (abs_sub _ _).trans (add_le_add (hopping_bound f ha.ne) ?_)
  rw [abs_mul,abs_of_pos hJ]
  exact mul_le_mul_of_nonneg_left (singlet_bound f x y) hJ.le

end FromZero.Patch
