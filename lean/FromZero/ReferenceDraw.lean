-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReferenceEstimate
public import FromZero.DrawBound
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

open Spin Coherent JointState GluePrice GlueAverage CellSurface FullCharge
variable {D₀ : Setup} {m p b η R w M δ W : ℝ} {q j l : ℕ}
    {I J S : Region d L}

def wallRate (d : Dim) (C : ℝ) :=
  exchangeDensity d.toNat / (2 * d.toReal) + localRate d C * ((2*d.toNat+1:ℕ):ℝ)

lemma wall_nn (d : Dim) (h : 0 ≤ C) : 0 ≤ wallRate d C := by
  have := Sec1.exchangeDensity_pos d
  have := Sec1.dim_toReal_pos d
  unfold wallRate localRate
  positivity

def spatialFee (R C W M : ℝ) (I B : Region d L) :=
  wallRate d C * (((boundary d L I).card:ℝ) / R^d.toNat) +
    (wallRate d C + W) * (((boundary d L B).card:ℝ) / R^d.toNat) +
    M * vol d R (layer I B)

def ReferenceBound (Z : Potential d L) (U m p δ W : ℝ) (g : Ensemble d L) :=
  ∀ B : Region d L, periodicMean d (fun t =>
      box Z U m (moved g t) B + chargeEdge U (moved g t) B) ≤
    (-p+δ) * regionVol (d := d) U B + W * boundaryVolume (d := d) U B

def denseSide (Z : Potential d L) (U m : ℝ) (f : Ensemble d L) (I : Region d L) :=
  box Z U m f I + chargeEdge U f I

lemma reference_draw (h : TrialData D₀ Z U m p)
    (hr : R = polaronR d U) (hd : Disjoint I B)
    (hδ : 0 ≤ δ) (hf : ReferenceBound Z U m p δ W g) (E : V d L → ℝ)
    (hcap : seaBulkDefect d L R (adjusted d D₀ U m) + 2*(D₀.C/U) + p ≤ M)
    (he : ∀ t, trialMargin D₀ U p I B ≤
      box Z U m f I + chargeEdge U f I +
      (box Z U m (moved g t) B + chargeEdge U (moved g t) B) +
      (E t + bulkError R (adjusted d D₀ U m) I B + bondFee d R I B)) :
    -p * vol d R I + -(δ * volume d U L) ≤
      denseSide Z U m f I + periodicMean d E + spatialFee R D₀.C₀ W M I B := by
  subst R
  let R := polaronR d U
  let μ := adjusted d D₀ U m
  have hu : 0 < U := by linarith only [D₀.hu,h.applies.1]
  have hp := HubbardSurface.polaronR_pos d hu
  have ht := (Outside.unifSiteLaw d L).mean_le (fun s _ => he (multipleFour d s))
  have h₁ := hf B
  unfold periodicMean at h₁ ⊢
  simp only [Law.mean_const,Law.mean_add] at ht h₁
  have h₂ := mul_le_mul_of_nonneg_left (GlueAverage.vol_mono hp B) hδ
  have h₃ := congrArg (fun t : ℝ => p*t) (GlueAverage.volume_split R hd)
  have h₄ := mul_le_mul_of_nonneg_right hcap
    (show 0 ≤ vol d R (layer I B) by unfold vol R; positivity)
  have hh : bulkError R μ I B = seaBulkDefect d L R μ * vol d R (layer I B) := by
    rw [bulkError,vol,mul_div_assoc]
  have heq : regionVol (d := d) U (I ∪ B)ᶜ = vol d R (layer I B) := by
    rw [show (I ∪ B)ᶜ = layer I B by ext; simp]; rfl
  rw [GlueAverage.vol_univ] at h₂ h₃
  unfold trialMargin at ht
  rw [hh,heq] at ht
  unfold spatialFee wallRate denseSide
  rw [show regionVol (d := d) U B = vol d R B from rfl] at h₁
  unfold boundaryVolume at h₁
  unfold edgeSize bondFee at ht
  unfold μ R at *
  unfold volume at ht ⊢
  simp only [div_eq_mul_inv] at ht h₁ h₂ h₃ h₄ ⊢
  linarith only [ht,h₁,h₂,h₃,h₄]

end FromZero.Patch
