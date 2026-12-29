-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GridTransfer
public import FromZero.PadEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {U : ℝ} {L : ℕ} [NeZero L]

lemma volume_pos (d : Dim) (L : ℕ) [NeZero L] (hu : 0 < U) :
    0 < volume d U L := div_pos (torusSites_pos_real d) (pow_pos (HubbardSurface.polaronR_pos d hu) _)

lemma energy_scale_eq (d : Dim) (hu : 0 < U) :
    U = 4 * polaronR d U ^ (d.toNat + 2) := by
  have hr : (↑(d.toNat+2:ℕ):ℝ) = d.toReal+2 := by
    cases d <;> norm_num [Dim.toReal,Dim.toNat]
  rw [← Real.rpow_natCast,hr]
  unfold polaronR exchangeJ
  rw [← Real.rpow_mul (div_nonneg (by norm_num) hu.le)]
  have hd2 : d.toReal + 2 ≠ 0 := by have := Sec1.dim_toReal_pos d; linarith
  have he : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -1 := by field_simp
  rw [he,Real.rpow_neg_one,inv_div]
  field_simp

lemma scale_le_U (hu : 0 < U) (hr : 1 ≤ polaronR d U) :
    polaronR d U ^ d.toNat ≤ U := by
  conv_rhs => rw [energy_scale_eq d hu]
  exact (pow_le_pow_right₀ hr (by omega : d.toNat ≤ d.toNat+2)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma sites_by_U (hu : 0 < U) (hr : 1 ≤ polaronR d U) (L : ℕ) :
    (torusSites d L:ℝ) / U ≤ volume d U L :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (pow_pos (HubbardSurface.polaronR_pos d hu) _) (scale_le_U hu hr)

lemma volume_le_sites (hr : 1 ≤ polaronR d U) (L : ℕ) :
    volume d U L ≤ torusSites d L := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hr)

lemma normalized_charge (d : Dim) (L : ℕ) (hu : 0 < U) :
    critical d U * torusSites d L = rhoStarConst d * volume d U L := by
  have hp := HubbardSurface.polaronR_pos d hu
  rw [critical,Real.rpow_neg hp.le,rpow_dim,volume]
  ring

lemma band_volume (hu : 0 < U) {b ν : ℝ} (hb : 8*b ≤ ν) {h : ℕ}
    (hd : holeDensity d L h ≤ (1-ν)*critical d U) :
    (h:ℝ) ≤ upper d b * volume d U L := by
  have hn := torusSites_pos_real d (L := L)
  have he := (div_le_iff₀ hn).mp hd
  rw [mul_assoc,normalized_charge d L hu,← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hb 1) (Sec1.rhoStarConst_pos d).le)
    (volume_pos d L hu).le)

lemma volume_for_grid (G : Layout d L) (U : ℝ) :
    ((G.centers G.k).card:ℝ) * G.scale U G.k ^ d.toNat = volume d U L := by
  rw [Layout.centers,card_corners d (level_dvd G le_rfl),Layout.scale,div_pow,← mul_div_assoc,
    Nat.cast_pow,← mul_pow,← Nat.cast_mul,Nat.div_mul_cancel (level_dvd G le_rfl),volume,torusSites,
    Nat.cast_pow]

lemma topSize_total (G : Layout d L) (hu : 0 < U) :
    topSize G U * (G.centers G.k).card = critical d U * torusSites d L := by
  rw [normalized_charge d L hu,← volume_for_grid G U,topSize]
  ring

lemma grid_positive (G : Layout d L) : 0 < ((G.centers G.k).card : ℝ) := by
  rw [Layout.centers,card_corners d (level_dvd G le_rfl)]
  exact Nat.cast_pos.mpr (pow_pos (Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) G.fits)
    (side_pos G _)) _)

end FromZero
