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

/-- Expand the expectation difference for one read over the occupation
basis. The identity holds for arbitrary real label weights. -/
lemma readOp_sum (j : ℕ) (w : Mark → Occupation d L → ℝ)
    (ψ : Vec d L) (A : Op d L) :
    readOp (d := d) j w ψ A =
      ∑ X, ∑ Y, -(charge (d := d) j w X Y *
        (star (ψ X) * (A (unitVec (d := d) Y) X * ψ Y)).re) := by
  unfold readOp unitVec
  simp_rw [expect_weighted_sum (d := d) A ψ]
  rw [expect_occupation_sum (d := d) A ψ,Finset.sum_comm (s := labels j),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_comm (s := labels j),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← Finset.sum_mul,charge,sub_mul,one_mul,neg_sub]

lemma entryPrice_symm (j : ℕ) (w : Mark → Occupation d L → ℝ)
    (Q : SetOfSites d L) (q : Bool) (X Y : Occupation d L) :
    entryPrice (d := d) j w Q q X Y = entryPrice (d := d) j w Q q Y X := by
  unfold entryPrice
  rw [changes_swap (d := d) Q q X Y,charge_symm (d := d) j w X Y]

/-- Bound the contribution of one occupation basis entry by the prices
at its two endpoints. The commutation hypotheses restrict every nonzero
entry to an admissible change. -/
lemma read_entry_bound (hn : readNorm (d := d) j w) {A : Op d L}
    (ho : OutsideCommute Q A) (hc : Commute A (localElectrons Q))
    (hd : q = true → Commute A (localDoublons Q))
    (ψ : Vec d L) (X Y : Occupation d L) :
    -(charge (d := d) j w X Y *
      (star (ψ X) * (A (unitVec (d := d) Y) X * ψ Y)).re) ≤
      onorm (d := d) A / 2 * (‖ψ X‖^2 * entryPrice (d := d) j w Q q X Y +
        ‖ψ Y‖^2 * entryPrice (d := d) j w Q q Y X) := by
  rw [entryPrice_symm (d := d) j w Q q Y X,← add_mul,entryPrice]
  have ha := onorm_nonneg (d := d) A
  have hp := Record.charge_nonneg (d := d) hn X Y
  by_cases he : A (unitVec (d := d) Y) X = 0
  · rw [he,zero_mul,mul_zero,Complex.zero_re,mul_zero,neg_zero]
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    split
    · exact hp
    exact le_rfl
  have hv : changes (d := d) Q q X Y :=
    ⟨entry_local ho hc he,fun hq => entry_double (hd hq) he⟩
  rw [ite_eq_left hv,← mul_neg]
  have hxy := (neg_le_abs _).trans (Complex.abs_re_le_norm
    (star (ψ X) * (A (unitVec (d := d) Y) X * ψ Y)))
  rw [norm_mul,norm_star,norm_mul] at hxy
  have hxy' := hxy.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (basis_entry_bound A X Y) (norm_nonneg (ψ Y)))
    (norm_nonneg (ψ X)))
  refine (mul_le_mul_of_nonneg_left hxy' hp).trans ?_
  linarith only [mul_nonneg (mul_nonneg hp ha) (sq_nonneg (‖ψ X‖ - ‖ψ Y‖))]

/-- Proposition 5.3. The expectation increase from a single normalized
read is bounded by the operator norm times the average row price. -/
theorem read_local (hn : readNorm (d := d) j w) {A : Op d L} (ho : OutsideCommute Q A)
    (hc : Commute A (localElectrons Q)) (hd : q = true → Commute A (localDoublons Q))
    (ψ : Vec d L) :
    readOp (d := d) j w ψ A ≤ onorm (d := d) A * avg (d := d) ψ (rowPrice (d := d) j w Q q) := by
  rw [readOp_sum (d := d) j w ψ A]
  refine (Finset.sum_le_sum (fun X _ => Finset.sum_le_sum
    (fun Y _ => read_entry_bound hn ho hc hd ψ X Y))).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun X Y => ‖ψ Y‖^2 * entryPrice (d := d) j w Q q Y X)]
  simp only [← Finset.mul_sum,avg,rowPrice]
  exact le_of_eq (by ring)

end FromZero.Record
