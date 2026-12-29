-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContactFloor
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

lemma contact_value {z : ℝ}
    (hz : chargeOp (d := d) Finset.univ ψ = (z:ℂ) • ψ) (hn : ‖ψ‖ = 1) (m : ℝ) :
    expect (tilted Z U m) ψ = expect (Z.ham U) ψ + contactRate d U m * z := by
  rw [tilted,contactRate,expect,expect,LinearMap.add_apply,LinearMap.smul_apply,
    hz,smul_smul,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
  rw [← Complex.ofReal_mul]
  simp only [RCLike.ofReal_one,one_pow,mul_one,Complex.add_re,Complex.ofReal_re]

lemma contact_ground (hU : 4*d.toReal ≤ U) (hs : 0 ≤ m)
    (hev : IsEvenTorusSize L) (ha : Applies D₀ U Z)
    (hf : ∀ h ≤ torusSites d L, rawFloor d U η L ≤ rawH d L U h + contactRate d U m * h) :
    rawFloor d U η L ≤ groundEnergy (tilted Z U m) ⊤ := by
  refine le_groundEnergy_tilted_of_electronSectors ha ?_
  intro n hn φ hφ h1
  rcases le_total n (torusSites d L) with h|h
  · let k := torusSites d L - n
    have hk : k ≤ torusSites d L := Nat.sub_le _ _
    have hv : φ ∈ sectorH d L k := by
      unfold sectorH k
      rwa [Nat.sub_sub_self h]
    have hz : chargeOp (d := d) Finset.univ φ = ((k:ℝ):ℂ) • φ := by
      rw [Complex.ofReal_natCast,chargeOp_univ_sectorH hk hv]
    rw [contact_value hz h1]
    exact (hf k hk).trans (add_le_add (positive_lower ha hk hv h1) le_rfl)
  · let k := n - torusSites d L
    have hk : k ≤ torusSites d L := by unfold k; omega
    have hv : φ ∈ electronSector (V d L × Fin 2) (torusSites d L + k) := by
      rwa [Nat.add_sub_of_le h]
    obtain ⟨Y,hy⟩ := ha.2.2.2
    have hc : chargeOp (d := d) Finset.univ φ = (Complex.ofReal (-(k:ℝ))) • φ := by
      rw [Complex.ofReal_neg,Complex.ofReal_natCast,chargeOp_univ_negative (d := d) hv]
    rw [contact_value hc h1,mul_neg,← sub_eq_add_neg]
    have hle : 2 * contactRate d U m ≤ U := by
      unfold contactRate
      linarith only [hU,div_nonneg hs (sq_nonneg (polaronR d U))]
    linarith only [hf k hk,rotated_negative_sector_lower hy hev hk hv h1,
      mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) k)]

theorem dense_floor (hu : 0 < U) (hU : 4*d.toReal ≤ U) (hs : 0 ≤ m)
    (hm : supportAt d U b m) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D₀ U Z →
      ∀ f : Ensemble d L, -(pressure d U b m + η) * volume d U L ≤ box Z U m f Finset.univ := by
  have hR := HubbardSurface.polaronR_pos d hu
  let δ := η / (polaronR d U ^ 2 * polaronR d U ^ d.toNat)
  filter_upwards [raw_contact hu hm (show 0 < δ by unfold δ; positivity)] with L hf
  intro inst Z hz f
  have h4 := hz.2.1
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos L) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  have h₁ := mul_le_mul_of_nonneg_left
    ((contact_ground hU hs hev hz (hf hev)).trans (avg_min f _)) (sq_nonneg (polaronR d U))
  have he : polaronR d U ^ 2 * (pricePerSite d U b m + δ) * torusSites d L =
      (pressure d U b m + η) * volume d U L := by
    unfold pricePerSite δ volume
    field_simp
  rw [box_total hz.2.2.1 hu ((by decide : 3 ≤ 4).trans hev.1) m,energy_total hz.2.2.1]
  unfold rawFloor at h₁
  linarith only [h₁,he]

end FromZero.Patch
