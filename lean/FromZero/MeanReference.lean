-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SharedMean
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

variable {D : ℝ}

def boundaryVolume (U : ℝ) (B : SetOfSites d L) :=
  ((boundary d L B).card:ℝ) / polaronR d U ^ d.toNat

def referenceCoeff (d : Dim) (C D : ℝ) :=
  D * (2 * (9:ℝ)^d.toNat) + samples d * (12 * (D+13)) * 2 +
    faceFactor d C * 2 + 272 * (d.toNat:ℝ) * (samples d * D * (2*d.toNat+1))

lemma reference_coeff_nn (d : Dim) (hc : 0 < C) (hD : 0 ≤ D) :
    0 ≤ referenceCoeff d C D := by
  have := faceFactor_pos d hc
  unfold referenceCoeff samples
  positivity

lemma ref_card_le (hu : 0 < U) {B A : SetOfSites d L} {c : ℝ}
    (h : (A.card:ℝ) ≤ c * (boundary d L B).card) :
    regionVol (d := d) U A ≤ c * boundaryVolume (d := d) U B := by
  rw [regionVol,boundaryVolume,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (pow_pos (HubbardSurface.polaronR_pos d hu) _).le

lemma reserve_mean_four (hu : 0 < U) (hl : 3 ≤ L) (f : Ensemble d L)
    (hD : ∑ x, doublePrice U f x ≤ D * volume d U L) (B : SetOfSites d L) :
    (Outside.unifSiteLaw d L).mean (fun s => ∑ x ∈ B, bondReserve U (moved f (multipleFour d s)) x) ≤
      samples d * (12 * (D + 13)) * regionVol (d := d) U B := by
  simp only [moved_reserve]
  apply sample_region hu B (reserve_nn U f)
  have hv := volume_pos d L hu
  have hd : 4 * (d.toNat:ℝ) ≤ 12 := by cases d <;> norm_num [Dim.toNat]
  have hn : 0 ≤ ∑ x, doublePrice U f x := Finset.sum_nonneg fun x _ => doublePrice_nn _ _ _
  refine (reserve_sum hu hl f).trans ?_
  linarith only [hD,mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (∑ x, doublePrice U f x) + 13 * volume d U L by positivity)]

lemma fee_bound (hu : 0 < U) (hc : 0 < C) (hD : 0 ≤ D) (B : SetOfSites d L) :
    D * regionVol (d := d) U (Leaf.strip B 4) +
      samples d * (12 * (D + 13)) * regionVol (d := d) U (Join.border (d := d) B) +
      faceFactor d C * regionVol (d := d) U (Join.border (d := d) B) +
      272 * (d.toNat:ℝ) * (samples d * D * regionVol (d := d) U (edgeLayer (d := d) B)) ≤
      referenceCoeff d C D * boundaryVolume (d := d) U B := by
  have h₁ := ref_card_le (B := B) (A := Leaf.strip B 4) (c := 2 * (9:ℝ)^d.toNat) hu (by
    have h := Nat.cast_le (α := ℝ) |>.mpr (strip_four_card B)
    push_cast at h
    linarith only [h])
  have h₂ := ref_card_le (B := B) (A := Join.border (d := d) B) (c := 2) hu
    (by exact_mod_cast Coherent.border_card (d := d) B)
  have h₃ := ref_card_le (B := B) (A := edgeLayer (d := d) B) (c := 2*d.toNat+1) hu
    (by exact_mod_cast Coherent.edge_card (d := d) B)
  have hs : 0 ≤ samples d := Nat.cast_nonneg _
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hD)
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ samples d * (12 * (D + 13)))))
    (mul_le_mul_of_nonneg_left h₂ (faceFactor_pos d hc).le))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ samples d * D)) (by positivity : 0 ≤ 272 * (d.toNat:ℝ)))).trans_eq ?_
  unfold referenceCoeff
  ring

end FromZero.Patch
