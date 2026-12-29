-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NegativeSector
public import FromZero.SectorMin
public import FromZero.BulkFloor
public import FromZero.FarCost
public import FromZero.SpatialScale
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {U η : ℝ} {h : ℕ}
    {Z : Potential d L} {ψ : Vec d L} {D : Setup}

lemma tilted_value (hu : 0 < U) {z : ℝ}
    (hz : chargeOp (d := d) Finset.univ ψ = (z:ℂ) • ψ) (hn : ‖ψ‖ = 1) :
    expect (tilted Z U (mZero d U)) ψ = expect (Z.ham U) ψ + tiltRate d U * z := by
  rw [tilted,tiltRate_eq d hu,expect,expect,LinearMap.add_apply,LinearMap.smul_apply,
    hz,smul_smul,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
  rw [← Complex.ofReal_mul]
  simp only [RCLike.ofReal_one,one_pow,mul_one,Complex.add_re,Complex.ofReal_re]

lemma tilted_holes (hu : 0 < U) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) :
    expect (tilted Z U (mZero d U)) ψ = expect (Z.ham U) ψ + tiltRate d U * h := by
  apply tilted_value hu _ hn
  rw [Complex.ofReal_natCast,chargeOp_univ_sectorH hh hψ]

lemma positive_lower (ha : Applies D U Z) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) :
    rawH d L U h ≤ expect (Z.ham U) ψ := by
  obtain ⟨Y,hy⟩ := ha.2.2.2
  have hm : Y.symm ψ ∈ sectorH d L h :=
    (hy.2.2.1 _ (Y.symm ψ)).mp (by rwa [Y.apply_symm_apply])
  have he := realization_expect hy (Y.symm ψ)
  rw [Y.apply_symm_apply] at he
  rw [he,raw_actual U hh]
  exact FixedU.variational _ hm ((Y.symm.norm_map _).trans hn)

theorem tilted_floor (hu : 0 < U) (hu' : 4*d.toReal ≤ U) (hs : 0 ≤ initial d U)
    (hev : IsEvenTorusSize L) (ha : Applies D U Z)
    (hf : ∀ h ≤ torusSites d L, rawFloor d U η L ≤ rawH d L U h + tiltRate d U * h) :
    rawFloor d U η L ≤ groundEnergy (tilted Z U (mZero d U)) ⊤ := by
  refine le_groundEnergy_tilted_of_electronSectors ha ?_
  intro n hn φ hφ h1
  rcases le_total n (torusSites d L) with h|h
  · let k := torusSites d L - n
    have hk : k ≤ torusSites d L := Nat.sub_le _ _
    have hv : φ ∈ sectorH d L k := by
      unfold sectorH k
      rwa [Nat.sub_sub_self h]
    rw [tilted_holes hu hk hv h1]
    exact (hf k hk).trans (add_le_add (positive_lower ha hk hv h1) le_rfl)
  · let k := n - torusSites d L
    have hk : k ≤ torusSites d L := by unfold k; omega
    have hv : φ ∈ electronSector (V d L × Fin 2) (torusSites d L + k) := by
      rwa [Nat.add_sub_of_le h]
    obtain ⟨Y,hy⟩ := ha.2.2.2
    have hc : chargeOp (d := d) Finset.univ φ = (Complex.ofReal (-(k:ℝ))) • φ := by
      rw [Complex.ofReal_neg,Complex.ofReal_natCast,chargeOp_univ_negative (d := d) hv]
    rw [tilted_value hu hc h1,mul_neg,← sub_eq_add_neg]
    exact (raw_floor_both hu' hs (hf k hk)).trans
      (sub_le_sub (rotated_negative_sector_lower hy hev hk hv h1) le_rfl)

lemma grand_tilt (hu : 0 < U) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) :
    grandCost Z U h ψ = polaronR d U ^ 2 *
      (expect (tilted Z U (mZero d U)) ψ - rawE d U 0 * torusSites d L) := by
  rw [tilted_holes hu hh hψ hn,grandCost,hn,one_pow,tiltRate,mZero,initial]
  ring

/-- A small grand energy implies small excess over the bottom of the tilted
operator on the full Fock space. The comparison holds in all hole sectors. -/
theorem defect_excess_small (hden : DensityLaw d) :
    ∀ᶠ U : ℝ in atTop, ∀ η : ℝ, 0 < η →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ D : Setup, ∀ Z : Potential d L, Applies D U Z →
    ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
    |grandCost Z U h ψ| ≤ η * volume d U L →
      defectExcess Z U (mZero d U) ψ ≤ 2 * η * torusSites d L := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*d.toReal),
    initial_exists d,slope_bounds hden,radius_large d] with U hu hu' hi hs hr
  intro η hη
  filter_upwards [raw_floor hu hi hη] with L hL
  intro inst hev D Z ha h hh ψ hψ hn he
  have hf := tilted_floor hu hu' hs.2 hev ha (hL hev)
  have ht := (abs_le.mp he).2.trans
    (mul_le_mul_of_nonneg_left (volume_le_sites hr L) hη.le)
  rw [grand_tilt hu hh hψ hn] at ht
  have hp : 1 ≤ polaronR d U ^ 2 := one_le_pow₀ hr
  have h₁ := ht.trans (le_mul_of_one_le_left
    (mul_nonneg hη.le (Nat.cast_nonneg _)) hp)
  have h₂ := le_of_mul_le_mul_left h₁ (zero_lt_one.trans_le hp)
  unfold rawFloor at hf
  unfold defectExcess
  linarith only [hf,h₂]

end FromZero
