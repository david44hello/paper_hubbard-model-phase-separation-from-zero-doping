-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.OffsetSum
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


variable {D₀ : Setup}

lemma zero_identity (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    rawH d L U 0 = rawHub d U L 0 * torusSites d L := by
  rw [rawHub_eq,div_mul_cancel₀ _ (torusSites_pos_real d).ne',rawH,torusE_eq]
  simp

lemma zero_count (hψ : ψ ∈ sectorH d L 0) (hn : ‖ψ‖ = 1) :
    ∑ x, count (pureState (d := d) ψ hn) x = 2 * expect (D d L) ψ := by
  have h := chargeOp_univ_sectorH (d := d) (Nat.zero_le _) hψ
  rw [chargeOp,LinearMap.sub_apply,Nat.cast_zero,zero_smul,sub_eq_zero] at h
  rw [count_sum,pure_avg,expect,LinearMap.add_apply,h,inner_add_right,
    Complex.add_re,← two_mul]
  rfl

def referenceRate (d : Dim) (D₀ : Setup) :=
  6 * (d.toNat:ℝ) * Circuit.defectNormCap d D₀.C₀

lemma reference_fee (hz : Applies D₀ U Z) (hψ : ψ ∈ sectorH d L 0)
    (hn : ‖ψ‖ = 1) (he : expect (Z.ham U) ψ = rawH d L U 0) :
    defectFee U (pureState (d := d) ψ hn) Finset.univ ≤ referenceRate d D₀ * volume d U L := by
  have h₁ := D₀.hu.trans hz.1
  have hu : 0 < U := by linarith only [h₁]
  have hε : D₀.C/U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith only [D₀.hu]) hu.le,(div_le_one hu).mpr hz.1⟩
  have hcost := doublon_upper hn (Circuit.potential_sub_D_onorm hz.2.2.1 h₁ D₀.hc hε)
  have hmin : rawHub d U L 0 ≤ 0 := by
    simpa [holeDensity] using rawHub_le_endpoint d U (Nat.zero_le (torusSites d L))
  rw [he,zero_identity] at hcost
  have h₂ := hcost.trans (add_le_of_nonpos_left
    (mul_nonpos_of_nonpos_of_nonneg hmin (Nat.cast_nonneg _)))
  have hR := HubbardSurface.polaronR_pos d hu
  have hv : polaronR d U ^ 2 * (4/U) * torusSites d L = volume d U L := by
    change polaronR d U ^ 2 * exchangeJ U * torusSites d L = _
    rw [Leaf.exchange_scale d hu,Real.rpow_neg hR.le,rpow_dim,volume,div_eq_inv_mul]
  rw [defectFee,zero_count hψ,referenceRate,← hv]
  have h₃ := (le_div_iff₀' hu).mpr h₂
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 12 * (d.toNat:ℝ) * polaronR d U ^ 2)).trans_eq ?_
  ring

end FromZero.Patch
