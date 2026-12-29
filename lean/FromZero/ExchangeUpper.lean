-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ExchangeLimit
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

open Leaf
variable {D₀ : Setup} {b m η : ℝ}

lemma short_total (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C)
    (f : Ensemble d L) :
    |f.avg (total Z.short)| ≤ localRate d C * exchangeJ U * ∑ x, count f x := by
  have h := short_sum Finset.univ Finset.univ (fun S => onorm (d := d) (Z.short S))
    (count f) (localRate d C * exchangeJ U) (fun _ => onorm_nonneg _) (count_nn f)
    (fun _ _ _ => Finset.subset_univ _) (fun x _ => short_at hz hu hc x)
  rw [total,avg_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans h)
  intro S _
  split
  · rename_i hd
    have he : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      Finset.disjoint_left.mp hd hx (Finset.mem_univ x)
    rw [he,hz.1.zero,avg_zero,abs_zero]
  exact short_avg hz f S

lemma tail_total (hz : Z.good U C ε r) (f : Ensemble d L) :
    |f.avg (total Z.tail)| ≤ ε * exchangeJ U * torusSites d L := by
  have h : weight 0 Z.tail ≤ ε * exchangeJ U := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    simpa only [zero_mul,Real.exp_zero,one_mul] using hz.2.2.2.2.2.2.2.2 x
  rw [mul_comm _ (torusSites d L:ℝ)]
  exact (avg_abs _ _).trans (total_onorm hz.2.2.2.1.zero h le_rfl)

lemma split_plain (Z : Potential d L) (U : ℝ) :
    Z.ham U = (ExactHubbard.Leaf.plain d L U).K U + total Z.short + total Z.tail := by
  rw [Potential.ham,Rotation.K,ExactHubbard.Leaf.plain]
  dsimp only
  rw [Assemble.core_total]
  simp only [total,Pi.add_apply,Finset.sum_add_distrib]
  abel

lemma zero_reverse (ha : Applies D₀ U Z) (hb : 4 * ExactHubbard.Leaf.pairConst d ≤ U)
    (hs : 4 * localRate d D₀.C₀ ≤ U) :
    torusF d L U 0 - D₀.C/U * exchangeJ U * torusSites d L ≤ rawH d L U 0 := by
  have hU := D₀.hu.trans ha.1
  have hu : 0 < U := by linarith
  have hL : 3 ≤ L := (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) ha.2.1)
  obtain ⟨ψ,hψ,hn,hzero⟩ := transformed_trial ha (Nat.zero_le _)
  have h := ExactHubbard.Leaf.plain_lower hL hU hb (Nat.zero_le _) hψ hn
  have hc := (abs_le.mp (short_total ha.2.2.1 hu D₀.hc (pureState (d := d) ψ hn))).1
  have ht := (abs_le.mp (tail_total ha.2.2.1 (pureState (d := d) ψ hn))).1
  rw [pure_avg,zero_count hψ] at hc
  rw [pure_avg] at ht
  have hd : 0 ≤ expect (D d L) ψ := by
    rw [double_mean]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hj : exchangeJ U ≤ 1 := (div_le_one hu).mpr hU
  have hk : 0 ≤ localRate d D₀.C₀ := mul_nonneg (Nat.cast_nonneg _) D₀.hc.le
  have he : 2*(localRate d D₀.C₀ * exchangeJ U) ≤ U/2 := by
    linarith only [hs,mul_le_of_le_one_right hk hj]
  rw [← hzero,split_plain,Spin.expect_add,Spin.expect_add]
  linarith only [h,hc,ht,mul_le_mul_of_nonneg_right he hd]

theorem exchange_close {D₀ : Setup} (hu : 0 < U) (hav : available d D₀ U)
    (hb : 4 * ExactHubbard.Leaf.pairConst d ≤ U) (hs : 4 * localRate d D₀.C₀ ≤ U) :
    |background d U - exchangeDensity d.toNat| ≤ D₀.C/U := by
  rw [abs_sub_comm,abs_le]
  refine ⟨ge_of_tendsto (residual_limit d hu) ?_,reference_lower hu hav⟩
  refine Eventually.of_forall fun n => ?_
  rw [residual_eq d hu]
  let L := 2*(2*n)+4
  have h4 : 4 ∣ L := ⟨n+1,by unfold L; omega⟩
  obtain ⟨Z,hZ⟩ := hav L h4
  have hp : 0 < exchangeJ U * (torusSites d L:ℝ) :=
    mul_pos (div_pos (by norm_num) hu) (torusSites_pos_real d)
  exact (le_div_iff₀ hp).mpr (by linarith only [zero_reverse hZ hb hs])

end FromZero.Patch
