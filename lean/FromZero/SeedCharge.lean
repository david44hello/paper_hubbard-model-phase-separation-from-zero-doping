-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedPieces
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

def waveFactor (d : Dim) : ℝ := zoneFactor d + 55^d.toNat

def nodeBasis (U : ℝ) (t : G.Record) (X : Occupation d L) :=
  overlapFactor d * (sparseMass G t X +
    waveFactor d * P G U t X * densityCap G U)

lemma waveFactor_pos (d : Dim) : 0 < waveFactor d :=
  add_pos (zone_pos d) (by positivity)

lemma nodeBasis_nn (hu : 0 < U) (t : G.Record) (X : Occupation d L) :
    0 ≤ nodeBasis G U t X := by
  have h₁ := sparseMass_nn G t X
  have h₂ := densityCap_pos G hu
  have h₃ : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have h₄ := overlap_pos d
  have h₅ := waveFactor_pos d
  unfold nodeBasis
  positivity

lemma mult_le_scale (hs : 1 ≤ G.scale U 0) (i : ℕ) :
    (G.mult i:ℝ) ≤ G.scale U i := by
  rw [scale_by_mult]
  exact le_mul_of_one_le_right (by positivity) hs

lemma sparse_profile_cap (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : 1 ≤ G.scale U 0) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0) (hi : i ≤ G.k) :
    profileMass G X i (nonfullSet G t i) ≤
      G.scale U i / Layout.gap b i * nodeBasis G U t X := by
  have hg := (mid_bound hb i).2
  have hℓ := hs.trans (Record.base_scale_le_level G hu i)
  have h₁ : 1 ≤ G.scale U i / Layout.gap b i :=
    (one_le_div hg.1).mpr (hg.2.trans ((by norm_num : (1/8:ℝ) ≤ 1).trans hℓ))
  have hp : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have h₂ := (densityCap_pos G hu).le
  have h₃ := zone_pos d
  have h₄ : zoneFactor d ≤ waveFactor d := le_add_of_nonneg_right (by positivity)
  refine (sparse_profile_mass G hu hb ht hX hi).trans ?_
  rw [nodeBasis,mul_left_comm (G.scale U i / _),mul_add (G.scale U i / _)]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (sparseMass_nn G t X) h₁) ?_) (overlap_pos d).le
  rw [← mul_assoc (G.scale U i / _),← mul_assoc (G.scale U i / _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp) h₂
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (G.scale U i)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul h₄ (mult_le_scale G hs i) (Nat.cast_nonneg _) (waveFactor_pos d).le) hg.1.le

lemma read_profile_cap (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : 1 ≤ G.scale U 0) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0) (hi : i < G.k) :
    profileMass G X i (readSet G t i) ≤
      G.scale U (i+1) ^ d.toNat * nodeBasis G U t X := by
  have h₁ := one_le_pow₀ (n := d.toNat) (hs.trans (Record.base_scale_le_level G hu (i+1)))
  have hp : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have h₂ := (densityCap_pos G hu).le
  have h₃ := zone_pos d
  have h₄ : (55:ℝ)^d.toNat ≤ waveFactor d := le_add_of_nonneg_left h₃.le
  refine (read_profile_mass G hu hb ht hX hi).trans ?_
  rw [nodeBasis,mul_left_comm (G.scale U (i+1) ^ _),mul_add (G.scale U (i+1) ^ _)]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (sparseMass_nn G t X) h₁) ?_) (overlap_pos d).le
  rw [← mul_assoc (G.scale U (i+1) ^ _),← mul_assoc (G.scale U (i+1) ^ _),
    mul_comm (G.scale U (i+1) ^ _) (waveFactor d)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h₄ (pow_le_pow_left₀ (Nat.cast_nonneg _) (mult_le_scale G hs _) _)
      (by positivity) (waveFactor_pos d).le) hp) h₂

end FromZero.Contours
