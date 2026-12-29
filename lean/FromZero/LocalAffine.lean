-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Price
public import FromZero.MixAffinity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Match
namespace Clean
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Expand the action of a linear operator in the occupation basis. -/
lemma occupation_action_sum (A : Op d L) (ψ : Vec d L) (X : Occupation d L) :
    A ψ X = ∑ Y : Occupation d L,
      A (WithLp.toLp 2 (fun Z => if Z = Y then 1 else 0)) X * ψ Y := by
  let e (Y : Occupation d L) : Vec d L :=
    WithLp.toLp 2 (fun Z => if Z = Y then 1 else 0)
  have hψ : ψ = ∑ Y, ψ Y • e Y := by
    ext Z
    simp [WithLp.ofLp_sum,smul_eq_mul,e,mul_ite]
  calc
    A ψ X = A (∑ Y, ψ Y • e Y) X :=
      congrArg (fun φ : Vec d L => A φ X) hψ
    _ = _ := by
      rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [map_smul,PiLp.smul_apply,smul_eq_mul]
      exact mul_comm _ _

/-- Every occupation basis matrix entry is bounded by the operator norm. -/
theorem basis_entry_bound (A : Op d L) (X Y : Occupation d L) :
    ‖A (WithLp.toLp 2 (fun Z => if Z = Y then 1 else 0)) X‖ ≤ onorm (d := d) A := by
  let e : Vec d L := WithLp.toLp 2 (fun Z => if Z = Y then 1 else 0)
  have he : ‖e‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e),PiLp.norm_sq_eq_of_L2,
      Finset.sum_eq_single Y]
    · simp [e]
    · intro Z _ hZ
      simp [e,hZ]
    · simp
  calc
    ‖A e X‖ ≤ ‖A e‖ := PiLp.norm_apply_le (A e) X
    _ ≤ onorm (d := d) A * ‖e‖ :=
      (LinearMap.toContinuousLinearMap A).le_opNorm e
    _ = _ := by rw [he,mul_one]

/-- The expectation as a double sum over occupation basis entries. -/
lemma expect_occupation_sum (A : Op d L) (ψ : Vec d L) :
    expect A ψ = ∑ X : Occupation d L, ∑ Y : Occupation d L,
      (star (ψ X) * (A (WithLp.toLp 2 (fun Z => if Z = Y then 1 else 0)) X * ψ Y)).re := by
  rw [expect,PiLp.inner_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  change (A ψ X * star (ψ X)).re = _
  rw [mul_comm,occupation_action_sum (d := d) A ψ X,Finset.mul_sum,Complex.re_sum]

private lemma weighted_entry_re (a b : ℝ) (u v c : ℂ) :
    (star ((a : ℂ) * u) * (c * ((b : ℂ) * v))).re =
      a * b * (star u * (c * v)).re := by
  rw [← Complex.re_ofReal_mul,Complex.ofReal_mul]
  simp only [Complex.star_def,map_mul,Complex.conj_ofReal]
  apply congrArg Complex.re
  ring

/-- A real diagonal weight contributes one factor at each endpoint
of the occupation basis matrix entry. -/
lemma expect_weighted_sum (A : Op d L) (ψ : Vec d L) (w : Occupation d L → ℝ) :
    expect A (weighted (d := d) w ψ) =
      ∑ X, ∑ Y, w X * w Y *
        (star (ψ X) * (A (WithLp.toLp 2 (fun Z => if Z = Y then 1 else 0)) X * ψ Y)).re := by
  rw [expect_occupation_sum (d := d)]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  simp only [weighted,WithLp.ofLp_toLp,weighted_entry_re]

/-- Proposition 4.1 energy error identity on finite Fock space.
Neither the vector nor the nonnegative families of masses need to be
normalized. -/
theorem weighted_loss {ι : Type} [Fintype ι] (p : Occupation d L → ι → ℝ)
    (hp : ∀ X i, 0 ≤ p X i) (A : Op d L) (ψ : Vec d L) :
    (∑ i, expect A (weighted (d := d) (fun X => Real.sqrt (p X i)) ψ)) - expect A ψ =
    -∑ X, ∑ Y, affLoss Finset.univ (p X) (p Y) *
      (star (ψ X) * (A (WithLp.toLp 2 (fun Z => if Z = Y then 1 else 0)) X * ψ Y)).re := by
  simp_rw [expect_weighted_sum (d := d) A ψ]
  rw [expect_occupation_sum (d := d) A ψ,Finset.sum_comm,
    ← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_comm,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hs : (∑ i, Real.sqrt (p X i * p Y i)) =
      ∑ i, Real.sqrt (p X i) * Real.sqrt (p Y i) :=
    Finset.sum_congr rfl fun i _ => Real.sqrt_mul (hp X i) _
  rw [← Finset.sum_mul,affLoss,hs,sub_mul,one_mul,neg_sub]

end Clean

end FromZero
