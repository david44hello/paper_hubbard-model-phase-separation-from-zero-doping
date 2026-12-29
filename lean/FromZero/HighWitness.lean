-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HighRegime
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

structure HighWitness (D₀ : Setup) (Z : Potential d L) (U b m p ξ δ : ℝ) where
  f : Ensemble d L
  n : ℕ
  rec₀ : Recorded d L n
  recorded : f.RecordedBy rec₀
  bound : ReferenceBound Z U m p ξ (highWall d D₀) f
  lower : (1-9*b)*rhoStarConst d ≤ vacancyDensity U f
  upper : f.avg (localVacancies Finset.univ) ≤ rhoStarConst d * volume d U L
  energy : ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
    surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
      (amplitudes g (numbered rec₀).ψ) ≤ δ * volume d U L
  load : ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
    Reference.load (polaronR d U) Finset.univ g (numbered rec₀) ≤
      loadCeiling d * vol d (polaronR d U) (Finset.univ : Region d L)

lemma ground_charge {h : ℕ} (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) :
    (pureState (d := d) ψ hn).avg (chargeOp Finset.univ) = h := by
  rw [pure_avg,expect,chargeOp_univ_sectorH hh hψ,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hn]
  simp

lemma high_charge (hu : 0 < U) (hm : m ∈ Set.Icc (0:ℝ) (kappaConst d+1))
    (hξ : ξ ≤ b*rhoStarConst d)
    (hh : |f.avg (chargeOp Finset.univ) / volume d U L - upper d b| ≤ ξ) :
    m * f.avg (chargeOp Finset.univ) ≤ highPrice d * volume d U L := by
  have hv := volume_pos d L hu
  have hb := (abs_nonneg _).trans (hh.trans hξ)
  have h₁ : f.avg (chargeOp Finset.univ) ≤ rhoStarConst d * volume d U L := by
    rw [← div_le_iff₀ hv]
    unfold ExactHubbard.upper at hh
    linarith only [hb,hξ,(abs_le.mp hh).2]
  rw [highPrice,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ hm.1).trans
    (mul_le_mul_of_nonneg_right hm.2 (mul_nonneg (Sec1.rhoStarConst_pos d).le hv.le))

end FromZero.Patch
