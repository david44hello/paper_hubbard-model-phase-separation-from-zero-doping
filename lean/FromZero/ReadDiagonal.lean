-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadLoss
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}

/-- The doublon operator is diagonal in the occupation basis, so a
normalized reading preserves its expectation. -/
lemma read_D (hn : readNorm (d := d) j w) (ψ : Vec d L) :
    readOp (d := d) j w ψ (D d L) = 0 := by
  unfold readOp
  apply sub_eq_zero.mpr
  simp_rw [Clean.expect_weighted_sum (d := d) (D d L) ψ]
  rw [Clean.expect_occupation_sum (d := d) (D d L) ψ,Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← Finset.sum_mul]
  by_cases he : X = Y
  · subst Y
    have hx : (∑ m ∈ labels j, w m X * w m X) = 1 := by
      simpa only [sq] using hn X
    rw [hx,one_mul]
  rw [D_apply (d := d)]
  simp [he]

/-- Pointwise normalization of the reading weights preserves the total
squared norm of the outcome vectors. -/
lemma read_mass (hn : readNorm (d := d) j w) (ψ : Vec d L) :
    (∑ m ∈ labels j, ‖weighted (d := d) (w m) ψ‖^2) = ‖ψ‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← one_mul (‖ψ X‖^2),← hn X,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ‖(w m X : ℂ) * ψ X‖^2 = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

/-- In the grand cost of a normalized reading, the doublon contribution
and all terms proportional to the squared norm cancel exactly. -/
theorem read_grand (hn : readNorm (d := d) j w) (ψ : Vec d L)
    (Z : Potential d L) (U : ℝ) (h : ℕ) :
    (∑ m ∈ labels j, grandCost Z U h (weighted (d := d) (w m) ψ)) - grandCost Z U h ψ =
      polaronR d U ^ 2 * readOp (d := d) j w ψ (interactions Z U) := by
  have hham : Z.ham U = (U:ℂ) • D d L + interactions Z U := by
    rw [Potential.ham,interactions,add_assoc ((U:ℂ) • D d L)]
  have he (φ : Vec d L) : expect (Z.ham U) φ =
      U * expect (D d L) φ + expect (interactions Z U) φ := by
    simp only [hham,expect,LinearMap.add_apply,LinearMap.smul_apply,
      inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
  have hD := read_D hn ψ
  rw [readOp,sub_eq_zero] at hD
  simp only [grandCost,he,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,read_mass hn,hD,readOp]
  ring

end FromZero.Record
