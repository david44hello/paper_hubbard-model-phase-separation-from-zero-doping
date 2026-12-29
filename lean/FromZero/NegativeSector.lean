-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PadEnergy
public import FixedU.Sectors
public import FixedU.RemovalLocal
public import HubbardSurface.Sec1Constants
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
open scoped InnerProductSpace
variable {d : Dim} {L h : ℕ} [NeZero L]

/-- Total signed charge on an occupation configuration is the number
of sites minus the number of electrons. -/
lemma chargeOp_univ_apply (ψ : Vec d L) (X : Occupation d L) :
    chargeOp (d := d) Finset.univ ψ X =
      ((torusSites d L : ℂ) - X.card) * ψ X := by
  have hn : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
  rw [chargeOp,localVacancies_eq,add_sub_cancel_right,Finset.card_univ,hn,
    LinearMap.sub_apply,PiLp.sub_apply,LinearMap.smul_apply,PiLp.smul_apply,
    Module.End.one_apply,smul_eq_mul,localElectrons_apply,sub_mul]
  simp

/-- The total charge is scalar on every electron-number sector.
The subtraction takes place after casting both counts. -/
lemma chargeOp_univ_electronSector {k : ℕ} {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) k) :
    chargeOp (d := d) Finset.univ ψ =
      ((torusSites d L : ℂ) - (k : ℂ)) • ψ := by
  ext X
  rw [chargeOp_univ_apply (d := d),PiLp.smul_apply,smul_eq_mul]
  by_cases hx : X.card = k
  · rw [hx]
  · simp [hψ X hx]

/-- The sector with N+h electrons has charge minus h. -/
lemma chargeOp_univ_negative {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) (torusSites d L + h)) :
    chargeOp (d := d) Finset.univ ψ = (-(h : ℂ)) • ψ := by
  rw [chargeOp_univ_electronSector (d := d) hψ,Nat.cast_add,
    ← sub_sub,sub_self,zero_sub]

/-- The sector with N-h electrons has charge plus h. -/
lemma chargeOp_univ_sectorH (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hψ : ψ ∈ sectorH d L h) :
    chargeOp (d := d) Finset.univ ψ = (h : ℂ) • ψ := by
  unfold sectorH at hψ
  rw [chargeOp_univ_electronSector (d := d) hψ,Nat.cast_sub hh,sub_sub_cancel]

/-- Centering adds U/2 times the total signed charge. -/
lemma hubbardOp_eq_model_add_charge (U : ℝ) (ψ : Vec d L) :
    hubbardOp (torusGraph d.toNat L) U ψ =
      hubbardModelOp (torusGraph d.toNat L) U ψ +
        ((U / 2 : ℝ) : ℂ) • chargeOp (d := d) Finset.univ ψ := by
  have hn : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
  ext X
  unfold hubbardOp hubbardModelOp
  simp only [LinearMap.add_apply,LinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,end_sum_apply,chargeOp_univ_apply (d := d)]
  simp_rw [defect_pair (d := d)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_sub_distrib,
    count_sites (d := d),Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn]
  push_cast
  ring

/-- In the sector above half filling the centering shift is negative. -/
lemma negative_centering (U : ℝ) {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) (torusSites d L + h)) :
    hubbardOp (torusGraph d.toNat L) U ψ =
      hubbardModelOp (torusGraph d.toNat L) U ψ -
        ((U / 2 * (h : ℝ) : ℝ) : ℂ) • ψ := by
  rw [hubbardOp_eq_model_add_charge (d := d),chargeOp_univ_negative (d := d) hψ,
    smul_smul,mul_neg,neg_smul,← sub_eq_add_neg,Complex.ofReal_mul,
    Complex.ofReal_natCast]

lemma negative_center_expect (U : ℝ) {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) (torusSites d L + h))
    (h1 : ‖ψ‖ = 1) :
    expect (hubbardOp (torusGraph d.toNat L) U) ψ =
      expect (hubbardModelOp (torusGraph d.toNat L) U) ψ - U / 2 * h := by
  unfold expect
  rw [negative_centering (d := d) U hψ,inner_sub_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K,h1]
  simp

/-- Particle-hole symmetry identifies the two centered minima.
Undoing the opposite centering shifts gives the full Uh penalty
for the uncentered Hamiltonian above half filling. -/
theorem negative_sector_lower (U : ℝ) (hL : IsEvenTorusSize L)
    (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) (torusSites d L + h))
    (h1 : ‖ψ‖ = 1) :
    rawH d L U h + U * h ≤
      expect (hubbardModelOp (torusGraph d.toNat L) U) ψ := by
  have hv : torusEMinus d L U h ≤ expect (hubbardOp (torusGraph d.toNat L) U) ψ :=
    FixedU.variational (hubbardOp (torusGraph d.toNat L) U) hψ h1
  rw [negative_center_expect (d := d) U hψ h1] at hv
  calc
    rawH d L U h + U * h = torusEMinus d L U h + U / 2 * h := by
      rw [rawH,HubbardSurface.Sec1.particle_hole_symm d L U h hL hh]
      ring
    _ ≤ _ := le_sub_iff_add_le.mp hv

/-- Section 5.1. Every unit vector of charge minus h in the realized
rotation has energy at least the h-hole minimum plus Uh. -/
theorem rotated_negative_sector_lower {U C : ℝ} {n : ℕ}
    {Y : RotationAt d L} {Z : Potential d L}
    (hy : Realization (d := d) Y Z U C n)
    (hL : IsEvenTorusSize L) (hh : h ≤ torusSites d L)
    {φ : Vec d L}
    (hφ : φ ∈ electronSector (V d L × Fin 2) (torusSites d L + h))
    (h1 : ‖φ‖ = 1) :
    rawH d L U h + U * h ≤ expect (Z.ham U) φ := by
  have hψ : Y.symm φ ∈ electronSector (V d L × Fin 2) (torusSites d L + h) :=
    (hy.2.2.1 (torusSites d L + h) (Y.symm φ)).mp (by rwa [Y.apply_symm_apply])
  have hn : ‖Y.symm φ‖ = 1 := (Y.symm.norm_map φ).trans h1
  have he := realization_expect hy (Y.symm φ)
  rw [Y.apply_symm_apply] at he
  rw [he]
  exact negative_sector_lower U hL hh hψ hn

end FromZero
