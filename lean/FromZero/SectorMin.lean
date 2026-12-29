-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PadEnergy
public import FromZero.Signed
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
open scoped InnerProductSpace

namespace SectorMin

/-- Projection onto configurations with exactly `n` occupied spin orbitals. -/
def proj (d : Dim) (L : ℕ) [NeZero L] (n : ℕ) : Op d L :=
  countProj (d := d) (L := L) Finset.card n

variable {d : Dim} {L : ℕ} [NeZero L]

lemma proj_apply (n : ℕ) (ψ : Vec d L) (X : Occupation d L) :
    proj d L n ψ X = if X.card = n then ψ X else 0 := rfl

lemma proj_mem (n : ℕ) (ψ : Vec d L) :
    proj d L n ψ ∈ electronSector (V d L × Fin 2) n := by
  intro X hX
  rw [proj_apply,ite_eq_right hX]

lemma proj_eq_self {n : ℕ} {ψ : Vec d L}
    (hψ : ψ ∈ electronSector (V d L × Fin 2) n) :
    proj d L n ψ = ψ := by
  ext X
  rw [proj_apply]
  by_cases hX : X.card = n
  · rw [ite_eq_left hX]
  · rw [ite_eq_right hX,hψ X hX]

lemma proj_symm (d : Dim) (L : ℕ) [NeZero L] (n : ℕ) :
    (proj d L n).IsSymmetric :=
  countProj_isSymmetric (d := d) (L := L) Finset.card n

/-- The electron sectors from zero through twice the number of sites
exhaust the full Fock space. -/
lemma sum_proj (ψ : Vec d L) :
    (∑ n ∈ Finset.range (2 * torusSites d L + 1), proj d L n) ψ = ψ := by
  have hsites : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
  have hcap : Fintype.card (V d L × Fin 2) = 2 * torusSites d L := by
    rw [Fintype.card_prod,Fintype.card_fin,hsites,Nat.mul_comm]
  ext X
  have hX : X.card ≤ 2 * torusSites d L :=
    (Finset.card_le_univ X).trans_eq hcap
  have hm : X.card ∈ Finset.range (2 * torusSites d L + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hX)
  rw [end_sum_apply,Finset.sum_eq_single_of_mem X.card hm]
  · rw [proj_apply,ite_eq_left rfl]
  · intro n _ hn
    rw [proj_apply,ite_eq_right (Ne.symm hn)]

/-- Sector preservation makes the quadratic form additive over the
electron projections. Symmetry is needed only for the projections. -/
theorem sum_expect_proj (A : Op d L)
    (ha : ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n,
      A ψ ∈ electronSector (V d L × Fin 2) n)
    (ψ : Vec d L) :
    (∑ n ∈ Finset.range (2 * torusSites d L + 1),
      expect A (proj d L n ψ)) = expect A ψ := by
  have hi (n : ℕ) :
      ⟪proj d L n ψ,A (proj d L n ψ)⟫_ℂ =
        ⟪ψ,A (proj d L n ψ)⟫_ℂ := by
    have hm := ha n _ (proj_mem (d := d) n ψ)
    rw [proj_symm d L n ψ _,proj_eq_self (d := d) hm]
  have hsum := congrArg (fun χ : Vec d L => (⟪ψ,A χ⟫_ℂ).re)
    (sum_proj (d := d) ψ)
  simpa only [LinearMap.sum_apply,map_sum,inner_sum,Complex.re_sum,expect,hi]
    using hsum

lemma sum_norm_sq_proj (ψ : Vec d L) :
    (∑ n ∈ Finset.range (2 * torusSites d L + 1),
      ‖proj d L n ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  simpa only [FixedU.expect_one (d := d)] using
    sum_expect_proj (d := d) (L := L) 1 (fun _ _ h => h) ψ

/-- Extend a unit-vector lower bound to the homogeneous quadratic form.
The zero vector requires no nonemptiness assumption on the subspace. -/
lemma lower_of_unit (A : Op d L) {K : Submodule ℂ (Vec d L)} {c : ℝ}
    (hc : ∀ ψ ∈ K, ‖ψ‖ = 1 → c ≤ expect A ψ)
    {ψ : Vec d L} (hψ : ψ ∈ K) :
    c * ‖ψ‖ ^ 2 ≤ expect A ψ := by
  by_cases hz : ψ = 0
  · simp [hz,expect]
  obtain ⟨φ,hφ,h1,he⟩ := exists_groundVector A K ⟨ψ,hψ,hz⟩
  have hlow : c ≤ groundEnergy A K := (hc φ hφ h1).trans_eq he
  exact (mul_le_mul_of_nonneg_right hlow (sq_nonneg ‖ψ‖)).trans
    (lower_homogeneous A hψ)

end SectorMin

variable {d : Dim} {L : ℕ} [NeZero L]

/-- A common lower bound on the normalized electron sectors gives the
homogeneous lower bound on every superposition of electron numbers. -/
theorem mul_norm_sq_le_expect_of_electronSectors (A : Op d L) {c : ℝ}
    (ha : ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n,
      A ψ ∈ electronSector (V d L × Fin 2) n)
    (hc : ∀ n ≤ 2 * torusSites d L,
      ∀ ψ ∈ electronSector (V d L × Fin 2) n, ‖ψ‖ = 1 → c ≤ expect A ψ)
    (ψ : Vec d L) :
    c * ‖ψ‖ ^ 2 ≤ expect A ψ := by
  rw [← SectorMin.sum_norm_sq_proj (d := d) ψ,Finset.mul_sum,
    ← SectorMin.sum_expect_proj (d := d) A ha ψ]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' : n ≤ 2 * torusSites d L :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  exact SectorMin.lower_of_unit (d := d) A (hc n hn')
    (SectorMin.proj_mem (d := d) n ψ)

/-- The full-space variational minimum inherits any common lower bound
on the unit vectors of the electron sectors. -/
theorem le_groundEnergy_top_of_electronSectors (A : Op d L) {c : ℝ}
    (ha : ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n,
      A ψ ∈ electronSector (V d L × Fin 2) n)
    (hc : ∀ n ≤ 2 * torusSites d L,
      ∀ ψ ∈ electronSector (V d L × Fin 2) n, ‖ψ‖ = 1 → c ≤ expect A ψ) :
    c ≤ groundEnergy A ⊤ := by
  obtain ⟨χ,_,hχ⟩ := projected_nonzero d L 0
  obtain ⟨ψ,_,h1,he⟩ := exists_groundVector A ⊤ ⟨χ,by simp,hχ⟩
  have h := mul_norm_sq_le_expect_of_electronSectors (d := d) A ha hc ψ
  rwa [h1,one_pow,mul_one,he] at h

/-- Each allowed hopping move removes and inserts one spin orbital.
The double-occupancy term is diagonal in the occupation basis. -/
lemma hubbardModelOp_mem_electronSector
    (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (U : ℝ)
    {n : ℕ} {ψ : Vec d L} (hψ : ψ ∈ electronSector (V d L × Fin 2) n) :
    hubbardModelOp G U ψ ∈ electronSector (V d L × Fin 2) n := by
  rw [hubbardModelOp,LinearMap.add_apply,LinearMap.smul_apply]
  apply Submodule.add_mem
  · intro X hX
    rw [hoppingOp_apply,neg_eq_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases ha : G.Adj x y
    · rw [ite_eq_left ha]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hne : (x,σ) ≠ (y,σ) := fun e => ha.ne (congrArg Prod.fst e)
      rw [create_annihilate_apply hne]
      by_cases h : (x,σ) ∈ X ∧ (y,σ) ∉ X
      · have hcard : (hopTo (y,σ) (x,σ) X).card = X.card := by
          rw [hopTo,Finset.card_insert_of_notMem
            (fun hm => h.2 (Finset.mem_of_mem_erase hm)),
            Finset.card_erase_add_one h.1]
        have hz := hψ (hopTo (y,σ) (x,σ) X) (by rwa [hcard])
        rw [ite_eq_left h,hz,mul_zero]
      · exact ite_eq_right h
    · exact ite_eq_right ha
  · apply Submodule.smul_mem
    change FixedU.D d L ψ ∈ electronSector (V d L × Fin 2) n
    intro X hX
    rw [FixedU.D_apply,hψ X hX,mul_zero]

/-- The signed charge of any region preserves total electron number. -/
lemma chargeOp_mem_electronSector (S : SetOfSites d L)
    {n : ℕ} {ψ : Vec d L} (hψ : ψ ∈ electronSector (V d L × Fin 2) n) :
    chargeOp (d := d) S ψ ∈ electronSector (V d L × Fin 2) n := by
  have he : chargeOp (d := d) S =
      smoothCharge (d := d) (fun x => if x ∈ S then 1 else 0) := by
    simp [smoothCharge,chargeOp,localVacancies,localDoublons,ite_smul,
      Finset.sum_sub_distrib]
  rw [he,charge_diagonal]
  intro X hX
  rw [FixedU.diag_apply,hψ X hX,mul_zero]

/-- Exact conjugation by a sector-preserving rotation transports number
conservation to the realized Hamiltonian. -/
lemma realization_ham_mem_electronSector
    {Z : Potential d L} {Y : RotationAt d L} {U C : ℝ} {depth : ℕ}
    (hy : Realization (d := d) Y Z U C depth)
    {n : ℕ} {ψ : Vec d L} (hψ : ψ ∈ electronSector (V d L × Fin 2) n) :
    Z.ham U ψ ∈ electronSector (V d L × Fin 2) n := by
  have hm : Y.symm ψ ∈ electronSector (V d L × Fin 2) n :=
    (hy.2.2.1 n (Y.symm ψ)).mp (by rwa [Y.apply_symm_apply])
  rw [← hy.2.1]
  change Y (hubbardModelOp (torusGraph d.toNat L) U (Y.symm ψ)) ∈
    electronSector (V d L × Fin 2) n
  exact (hy.2.2.1 n _).mpr
    (hubbardModelOp_mem_electronSector (d := d) (torusGraph d.toNat L) U hm)

/-- The tilted Hamiltonian preserves every electron sector for every
real tilt parameter. -/
theorem tilted_preserves_electronSector
    {D : Setup} {U : ℝ} {Z : Potential d L} (ha : Applies D U Z) (μ : ℝ) :
    ∀ n : ℕ, ∀ ψ ∈ electronSector (V d L × Fin 2) n,
      tilted Z U μ ψ ∈ electronSector (V d L × Fin 2) n := by
  obtain ⟨Y,hy⟩ := ha.2.2.2
  intro n ψ hψ
  rw [tilted,LinearMap.add_apply,LinearMap.smul_apply]
  apply Submodule.add_mem
  · exact realization_ham_mem_electronSector hy hψ
  · apply Submodule.smul_mem
    exact chargeOp_mem_electronSector (d := d) Finset.univ hψ

/-- A uniform sector estimate for the tilted Hamiltonian suffices for
the unrestricted ground-energy term in the cleaning inequality. -/
theorem le_groundEnergy_tilted_of_electronSectors
    {D : Setup} {U μ c : ℝ} {Z : Potential d L} (ha : Applies D U Z)
    (hc : ∀ n ≤ 2 * torusSites d L,
      ∀ ψ ∈ electronSector (V d L × Fin 2) n, ‖ψ‖ = 1 →
        c ≤ expect (tilted Z U μ) ψ) :
    c ≤ groundEnergy (tilted Z U μ) ⊤ :=
  le_groundEnergy_top_of_electronSectors (d := d) (tilted Z U μ)
    (tilted_preserves_electronSector ha μ) hc

end FromZero
