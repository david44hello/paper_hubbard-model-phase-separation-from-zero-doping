-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ShareCharge
public import FromZero.BondReserve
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

lemma local_moment (hz : Z.good U C ε r) (hu : 160 ≤ U) (hc : 0 < C)
    (he : ε ≤ 1) (hm : 0 ≤ m) (f : Ensemble d L) (x : V d L) :
    |localShare Z U m f x| + U / 2 * doublePrice U f x ≤
      2 * localShare Z U m f x + 3 * (m * f.avg (emptyOp x) + bondReserve U f x +
        faceFactor d C / polaronR d U ^ d.toNat) := by
  have hp : 0 < U := by linarith
  have hs := (abs_le.mp (share_abs hz hp hc he f x)).1
  have hn : -(∑ y, Join.link f U x y) ≤ bondReserve U f x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ => le_max_left _ _
  have hd : 4*d.toReal ≤ U := by cases d <;> norm_num [Dim.toReal] <;> linarith
  have ha : 0 ≤ background d U / polaronR d U ^ d.toNat := by
    rw [background_scale d hp]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (raw_zero_nonpos d hp))
  have hh := mul_le_mul_of_nonneg_right hd (doublePrice_nn U f x)
  have h₀ := mul_nonneg hm (Join.avg_double f x)
  have h₁ := mul_nonneg hm (Join.avg_empty f x)
  have h₂ := reserve_nn U f x
  have h₃ := div_nonneg (faceFactor_pos d hc).le
    (pow_pos (HubbardSurface.polaronR_pos d hp) d.toNat).le
  unfold doublePrice at hh
  rw [← le_sub_iff_add_le,abs_le]
  simp only [localShare,Join.atom,Pi.zero_apply,doublePrice,sub_zero]
  constructor
  · linarith only [ha,hh,hn,h₀,hs,mul_nonneg hp.le (mul_nonneg (sq_nonneg (polaronR d U)) (Join.avg_double f x))]
  · linarith only [ha,hh,hn,h₀,hs,h₁,h₂,h₃]

def momentRate (d : Dim) (C K : ℝ) := 2 + 3 * (K + 12 * 13 + faceFactor d C)

lemma moment_rate_pos (d : Dim) (hc : 0 < C) {K : ℝ} (hk : 0 ≤ K) :
    0 < momentRate d C K := by
  have := faceFactor_pos d hc
  unfold momentRate
  positivity

lemma moment_total (hz : Z.good U C ε r) (hu : 160 ≤ U) (hl : 3 ≤ L) (hc : 0 < C)
    (he : ε ≤ 1) (hm : m ∈ Set.Icc (0:ℝ) (polaronR d U^2))
    (hf : box Z U m f Finset.univ ≤ volume d U L)
    {K : ℝ} (hq : m * f.avg (chargeOp Finset.univ) ≤ K * volume d U L) :
    (∑ x, |localShare Z U m f x|) + U / 4 * (∑ x, doublePrice U f x) ≤
      momentRate d C K * volume d U L := by
  have hp : 0 < U := by linarith only [hu]
  have hv := volume_pos d L hp
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => local_moment hz hu hc he hm.1 f x
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,sites_card,
    share_total hz] at h
  have ha : (torusSites d L:ℝ) * (faceFactor d C / polaronR d U ^ d.toNat) =
      faceFactor d C * volume d U L := by unfold volume; ring
  rw [ha] at h
  have hn : 0 ≤ ∑ x, doublePrice U f x := Finset.sum_nonneg fun x _ => doublePrice_nn _ _ _
  have hb := (reserve_sum hp hl f).trans (mul_le_mul_of_nonneg_right
    (show 4 * (d.toNat:ℝ) ≤ 12 by cases d <;> norm_num [Dim.toNat]) (by positivity))
  have hD : m * (∑ x, f.avg (doubleOp x)) ≤ ∑ x, doublePrice U f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right hm.2 (Join.avg_double _ _)
  rw [chargeOp,avg_sub,localVacancies,localDoublons,avg_sum,avg_sum] at hq
  unfold momentRate
  linarith only [h,hb,hf,hD,hq,mul_le_mul_of_nonneg_right hu hn,hn]

end FromZero.Patch
