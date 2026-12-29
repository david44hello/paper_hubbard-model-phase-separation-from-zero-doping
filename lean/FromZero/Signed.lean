-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TwoTails
public import FromZero.Transport
public import FromZero.RealHoles
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut Match
variable {d : Dim} {L : ℕ} [NeZero L]

def signedCount (g : V d L → ℝ) (X : Occupation d L) : ℝ :=
  (∑ x ∈ emptySites X, g x) - (∑ x ∈ doublons (d := d) X, g x)

theorem charge_diagonal (g : V d L → ℝ) (y : Vec d L) :
    smoothCharge (d := d) g y = diagOp (signedCount (d := d) g) y := by
  ext X
  rw [smoothCharge,end_sum_apply,diag_apply,signedCount,emptySites,FixedU.doublons,
    Finset.sum_filter,Finset.sum_filter,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_sum,sub_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,chargeOp,localVacancies,
    localDoublons,Finset.sum_singleton,LinearMap.sub_apply,PiLp.sub_apply,
    empty_apply (d := d),double_apply (d := d)]
  split_ifs <;> simp

theorem sharp_signed (S : SetOfSites d L) (X : Occupation d L) :
    missing (d := d) S X = signedCount (d := d) (fun x => if x ∈ S then 1 else 0) X := by
  let e : Vec d L := EuclideanSpace.single X 1
  have he : e X = 1 := by simp [e]
  have h : chargeOp (d := d) S =
      smoothCharge (d := d) (fun x => if x ∈ S then 1 else 0) := by
    simp [smoothCharge,chargeOp,localVacancies,localDoublons,ite_smul,Finset.sum_sub_distrib]
  have hz := congrArg (fun A : Op d L => A e X) h
  dsimp only at hz
  rw [charge_diagonal,diag_apply,chargeOp,localVacancies_eq,add_sub_cancel_right,
    LinearMap.sub_apply,PiLp.sub_apply,LinearMap.smul_apply,PiLp.smul_apply,
    Module.End.one_apply,smul_eq_mul,localElectrons_apply,he,mul_one,mul_one,mul_one] at hz
  exact Complex.ofReal_injective (by simpa [missing] using hz)

theorem signed_error {X : Occupation d L} (ha : allowed (defects (d := d) X))
    (g : V d L → ℝ) :
    |signedCount (d := d) g X - count (bare (d := d)) (defects (d := d) X) g| ≤
      mean (bare (d := d)) (defects (d := d) X) false
        (fun π => ∑ p ∈ π, |g p.1 - g p.2|) := by
  have hp := positive_law (d := d) (bare_bounded d L) ha false
  have hw : ∀ x y, 0 ≤ (bare (d := d) (L := L)).w x y :=
    fun x y => (kernel_pos (n := d.toNat) (dist := distance (d := d))
      (fun _ _ => Real.sqrt_nonneg _) x y).le
  simpa only [extract_holes,extract_doubles,signedCount] using
    mean_discrepancy _ _ hw hp g

theorem signed_commutator {Y : RotationAt d L} {Z : Potential d L}
    {U C : ℝ} {k : ℕ} (hy : Realization (d := d) Y Z U C k)
    {g : V d L → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ x y, (torusGraph d.toNat L).Adj x y → |g x - g y| ≤ Δ)
    (x : Vec d L) :
    ‖Y (diagOp (signedCount (d := d) g) x) - diagOp (signedCount (d := d) g) (Y x)‖ ≤
      C/U * Δ * (variationSet g).card * ‖x‖ := by
  have h := hy.2.2.2.2 g Δ hΔ hg hl
  let T := conjugate Y (smoothCharge g) - smoothCharge g
  have hc := ((LinearMap.toContinuousLinearMap T).le_opNorm (Y x)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖Y (smoothCharge g (Y.symm (Y x))) - smoothCharge g (Y x)‖ ≤ _ at hc
  rw [Y.symm_apply_apply,Y.norm_map,charge_diagonal,charge_diagonal] at hc
  exact hc

end FromZero
