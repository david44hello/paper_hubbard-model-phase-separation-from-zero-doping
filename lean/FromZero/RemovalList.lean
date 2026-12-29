-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NegativeSector
public import FromZero.Cleaning
public import ExactHubbard.Removal
public import FixedU.RemovalLocal
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace Clean
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Every configuration in the support has a doublon at each site of `S`. -/
def fullAt (S : SetOfSites d L) (ψ : Vec d L) : Prop :=
  ∀ X, ψ X ≠ 0 → S ⊆ doublons (d := d) X

/-- Remove one down electron at each selected site, in an order fixed by `S`. -/
def removeSites (S : SetOfSites d L) (ψ : Vec d L) : Vec d L :=
  S.toList.foldl (fun φ x => removeDown (d := d) x φ) ψ

lemma fullAt.double_eq {S : SetOfSites d L} {ψ : Vec d L} {x : V d L}
    (h : fullAt (d := d) S ψ) (hx : x ∈ S) :
    doubleOp x ψ = ψ := by
  ext X
  rw [double_apply (d := d)]
  by_cases hX : ψ X = 0
  · simp [hX]
  · have hm : (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∈ X := by
      simpa [FixedU.doublons] using h X hX hx
    rw [ite_eq_left hm]

/-- Removing the down electron at `x` leaves all other selected sites full. -/
lemma fullAt.after_removeDown {S : SetOfSites d L} {ψ : Vec d L} {x : V d L}
    (h : fullAt (d := d) (insert x S) ψ) (hx : x ∉ S) :
    fullAt (d := d) S (removeDown (d := d) x ψ) := by
  intro Y hY y hy
  rw [removeDown_apply (d := d)] at hY
  split at hY
  · rename_i hp
    have hm := h (insert (x, (1 : Fin 2)) Y) (right_ne_zero_of_mul hY)
      (Finset.mem_insert_of_mem hy)
    rw [doublons_insert_down (d := d) hp.1 hp.2] at hm
    exact (Finset.mem_insert.mp hm).resolve_left (fun he => hx (he ▸ hy))
  · contradiction

/-- A single removal lowers the total doublon number by one. -/
lemma D_mul_removeDown (x : V d L) :
    D d L * removeDown (d := d) x =
      removeDown (d := d) x * D d L - removeDown (d := d) x := by
  ext ψ Y
  simp only [Module.End.mul_apply,LinearMap.sub_apply,PiLp.sub_apply,
    D_apply (d := d),removeDown_apply (d := d)]
  by_cases hx : (x, (0 : Fin 2)) ∈ Y ∧ (x, (1 : Fin 2)) ∉ Y
  · have hnot : x ∉ FixedU.doublons (d := d) Y := by
      simp [FixedU.doublons,hx.2]
    simp only [ite_eq_left hx,doublons_insert_down (d := d) hx.1 hx.2,
      Finset.card_insert_of_notMem hnot,Nat.cast_add,Nat.cast_one]
    ring
  · simp [hx]

/-- A single removal raises the total signed charge by one. -/
lemma chargeOp_univ_mul_removeDown (x : V d L) :
    chargeOp (d := d) Finset.univ * removeDown (d := d) x =
      removeDown (d := d) x * chargeOp (d := d) Finset.univ +
        removeDown (d := d) x := by
  ext ψ Y
  simp only [Module.End.mul_apply,LinearMap.add_apply,PiLp.add_apply,
    chargeOp_univ_apply (d := d),removeDown_apply (d := d)]
  by_cases hx : (x, (0 : Fin 2)) ∈ Y ∧ (x, (1 : Fin 2)) ∉ Y
  · simp only [ite_eq_left hx,Finset.card_insert_of_notMem hx.2,
      Nat.cast_add,Nat.cast_one]
    ring
  · simp [hx]

/-- On the range of the local doublon projection, removal preserves
the inner product against a second vector undergoing the same removal. -/
lemma inner_removeDown_of_double (x : V d L) (ψ φ : Vec d L)
    (hp : doubleOp x ψ = ψ) :
    ⟪removeDown (d := d) x ψ,removeDown (d := d) x φ⟫_ℂ = ⟪ψ,φ⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right,← Module.End.mul_apply,
    adjoint_removeDown_mul_self (d := d),
    ← doubleOp_isSymmetric (d := d) x ψ φ,hp]

/-- Convert a scalar commutator with one removal into the corresponding
change of expectation, keeping the mass of the input vector explicit. -/
lemma expect_removeDown_shift (x : V d L) (ψ : Vec d L)
    (hp : doubleOp x ψ = ψ) (A : Op d L) (c : ℝ)
    (ha : A * removeDown (d := d) x =
      removeDown (d := d) x * A + (c : ℂ) • removeDown (d := d) x) :
    expect A (removeDown (d := d) x ψ) = expect A ψ + c * ‖ψ‖^2 := by
  have he : A (removeDown (d := d) x ψ) =
      removeDown (d := d) x (A ψ) + (c : ℂ) • removeDown (d := d) x ψ :=
    LinearMap.congr_fun ha ψ
  have hn : (⟪ψ,ψ⟫_ℂ).re = ‖ψ‖^2 := FixedU.expect_one (d := d) ψ
  unfold expect
  rw [he,inner_add_right,inner_smul_right,
    inner_removeDown_of_double (d := d) x ψ (A ψ) hp,
    inner_removeDown_of_double (d := d) x ψ ψ hp,
    Complex.add_re,Complex.re_ofReal_mul,hn]

/-- Iterate a common scalar commutator over the selected sites.
The support condition is propagated along the list, so each removal
preserves the mass used in all subsequent expectation changes. -/
lemma remove_expect_shift (S : SetOfSites d L) (ψ : Vec d L)
    (h : fullAt (d := d) S ψ) (A : Op d L) (c : ℝ)
    (ha : ∀ x ∈ S, A * removeDown (d := d) x =
      removeDown (d := d) x * A + (c : ℂ) • removeDown (d := d) x) :
    expect A (removeSites (d := d) S ψ) =
      expect A ψ + c * (S.card * ‖ψ‖^2) := by
  have hlist (xs : List (V d L)) :
      xs.Nodup → xs.toFinset ⊆ S →
      ∀ φ : Vec d L, fullAt (d := d) xs.toFinset φ →
        expect A (xs.foldl (fun χ x => removeDown (d := d) x χ) φ) =
          expect A φ + c * (xs.toFinset.card * ‖φ‖^2) := by
    induction xs with
    | nil =>
      intro _ _ φ _
      simp
    | cons x xs ih =>
      intro hn hs φ hf
      obtain ⟨hx,hn'⟩ := List.nodup_cons.mp hn
      have hx' : x ∉ xs.toFinset := by
        simpa only [List.mem_toFinset] using hx
      rw [List.toFinset_cons] at hs hf ⊢
      have hxS : x ∈ S := hs (Finset.mem_insert_self _ _)
      have ht : xs.toFinset ⊆ S :=
        fun _ hy => hs (Finset.mem_insert_of_mem hy)
      have hp : doubleOp x φ = φ :=
        fullAt.double_eq (d := d) hf (Finset.mem_insert_self _ _)
      have htail := fullAt.after_removeDown (d := d) hf hx'
      have hm : ‖removeDown (d := d) x φ‖^2 = ‖φ‖^2 := by
        rw [norm_sq_removeDown (d := d),← Remove.norm_double (d := d),hp]
      have he := expect_removeDown_shift (d := d) x φ hp A c (ha x hxS)
      rw [List.foldl_cons,ih hn' ht _ htail,he,hm,
        Finset.card_insert_of_notMem hx',Nat.cast_add,Nat.cast_one]
      ring
  have he := hlist S.toList (Finset.nodup_toList S)
  rw [Finset.toList_toFinset] at he
  exact he (Finset.Subset.refl S) ψ h

theorem remove_mass (S : SetOfSites d L) (ψ : Vec d L) (h : fullAt (d := d) S ψ) :
    ‖removeSites (d := d) S ψ‖^2 = ‖ψ‖^2 := by
  simpa only [FixedU.expect_one (d := d),zero_mul,add_zero] using
    remove_expect_shift (d := d) S ψ h 1 0 (by
      intro x _
      simp)

theorem remove_outside (S : SetOfSites d L) (ψ : Vec d L) (h : fullAt (d := d) S ψ)
    {A : Op d L} {Q : SetOfSites d L} (ha : OutsideCommute Q A) (hd : Disjoint S Q) :
    expect A (removeSites (d := d) S ψ) = expect A ψ := by
  simpa only [zero_mul,add_zero] using
    remove_expect_shift (d := d) S ψ h A 0 (by
      intro x hx
      rw [Complex.ofReal_zero,zero_smul,add_zero]
      exact (ha.removeDown (Finset.disjoint_left.mp hd hx)).eq)

theorem remove_number (S : SetOfSites d L) (ψ : Vec d L) (h : fullAt (d := d) S ψ) :
    expect (D d L) (removeSites (d := d) S ψ) =
      expect (D d L) ψ - S.card * ‖ψ‖^2 := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    remove_expect_shift (d := d) S ψ h (D d L) (-1) (by
      intro x _
      rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,← sub_eq_add_neg]
      exact D_mul_removeDown (d := d) x)

theorem remove_charge (S : SetOfSites d L) (ψ : Vec d L) (h : fullAt (d := d) S ψ) :
    expect (chargeOp (d := d) Finset.univ) (removeSites (d := d) S ψ) =
      expect (chargeOp (d := d) Finset.univ) ψ + S.card * ‖ψ‖^2 := by
  simpa only [one_mul] using
    remove_expect_shift (d := d) S ψ h (chargeOp (d := d) Finset.univ) 1 (by
      intro x _
      rw [Complex.ofReal_one,one_smul]
      exact chargeOp_univ_mul_removeDown (d := d) x)

end Clean

end FromZero
