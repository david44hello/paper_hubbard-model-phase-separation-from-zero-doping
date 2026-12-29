-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HighProjection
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

open Coherent Restore FixedU.Marginal
variable {D₀ : Setup} {m p b η δ ξ H : ℝ} {n : ℕ}
    {P₀ : Recorded d L n} {g₀ : TJConf (V d L) → ℝ}

def highPrice (d : Dim) := (kappaConst d+1) * rhoStarConst d

def highMoment (d : Dim) (D₀ : Setup) := momentRate d D₀.C₀ (highPrice d)

def highWall (d : Dim) (D₀ : Setup) := referenceCoeff d D₀.C₀ (highMoment d D₀)

lemma high_price_pos (d : Dim) : 0 < highPrice d :=
  mul_pos (add_pos (Sec1.kappaConst_pos d) one_pos) (Sec1.rhoStarConst_pos d)

lemma high_moment_pos (d : Dim) (D₀ : Setup) : 0 < highMoment d D₀ :=
  moment_rate_pos d D₀.hc (high_price_pos d).le

lemma high_wall_nn (d : Dim) (D₀ : Setup) : 0 ≤ highWall d D₀ :=
  reference_coeff_nn d D₀.hc (high_moment_pos d D₀).le

lemma high_double (h : TrialData D₀ Z U m p) (hu : 160 ≤ U)
    (hm : m ∈ Set.Icc (0:ℝ) (polaronR d U ^ 2))
    (hq : m * f.avg (chargeOp Finset.univ) ≤ highPrice d * volume d U L)
    (hf : box Z U m f Finset.univ ≤ volume d U L) :
    (∑ x, doublePrice U f x) ≤ 4 * highMoment d D₀ / U * volume d U L := by
  have hl := Nat.le_of_dvd (NeZero.pos L) h.applies.2.1
  have hp : 0 < U := by linarith only [hu]
  have ht := moment_total h.applies.2.2.1 hu (by omega) D₀.hc ((div_le_one hp).mpr
    h.applies.1) hm hf hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,highMoment]
  linarith only [ht,Finset.sum_nonneg (s := Finset.univ)
    (fun x _ => abs_nonneg (localShare Z U m f x))]

lemma high_interval (hu : 0 < U) (hr : 1 ≤ polaronR d U)
    (hξ : ξ ≤ b*rhoStarConst d)
    (hh : |f.avg (chargeOp Finset.univ) / volume d U L - upper d b| ≤ ξ)
    (hd : (∑ x, doublePrice U f x) ≤ b*rhoStarConst d * volume d U L) :
    (1-9*b)*rhoStarConst d ≤ vacancyDensity U f ∧
      f.avg (localVacancies Finset.univ) ≤ rhoStarConst d * volume d U L := by
  have hv := volume_pos d L hu
  have hn : 0 ≤ f.avg (D d L) := by
    rw [D,avg_sum]
    exact Finset.sum_nonneg fun x _ => Join.avg_double _ _
  have he : f.avg (chargeOp Finset.univ) =
      f.avg (localVacancies Finset.univ) - f.avg (D d L) := by rw [chargeOp,avg_sub]; rfl
  have hb : 0 ≤ b * rhoStarConst d := (abs_nonneg _).trans (hh.trans hξ)
  rw [double_total] at hd
  have hd' := (le_mul_of_one_le_left hn (one_le_pow₀ hr (n := 2))).trans hd
  rw [he,ExactHubbard.upper,abs_le] at hh
  rw [vacancyDensity,le_div_iff₀ hv]
  have h₁ := (le_div_iff₀ hv).mp (le_sub_iff_add_le'.mp hh.1)
  have h₂ := (div_le_iff₀ hv).mp (sub_le_iff_le_add.mp hh.2)
  constructor <;> linarith only [h₁,h₂,hn,hd',mul_le_mul_of_nonneg_right hξ hv.le,
    mul_nonneg hb hv.le]

end FromZero.Patch
