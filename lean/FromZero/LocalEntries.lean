-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Cleaning
public import FromZero.Price
public import FixedU.RemovalLocal
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Clean
variable {d : Dim} {L : ℕ} [NeZero L]

/-- The physical occupation basis vector at `X`. -/
def unitVec (X : Occupation d L) : Vec d L :=
  WithLp.toLp 2 fun Y => if Y = X then 1 else 0

lemma unitVec_apply (X Y : Occupation d L) :
    unitVec (d := d) X Y = if Y = X then 1 else 0 := rfl

/-- Agreement of every exterior spin orbital and equality of the
signed missing charge inside the support. -/
def adjacentOn (Q : SetOfSites d L) (X Y : Occupation d L) : Prop :=
  (∀ x ∉ Q, ∀ σ : Fin 2, (x,σ) ∈ X ↔ (x,σ) ∈ Y) ∧
    missing (d := d) Q X = missing (d := d) Q Y

/-- A nonzero matrix entry of an operator commuting with a diagonal
count connects configurations with the same count. -/
lemma entry_count {A N : Op d L} {f : Occupation d L → ℕ}
    (hn : ∀ ψ X, N ψ X = (f X : ℂ) * ψ X) (hc : Commute A N)
    {X Y : Occupation d L} (he : A (unitVec (d := d) Y) X ≠ 0) :
    f X = f Y := by
  have hy : N (unitVec (d := d) Y) =
      (f Y : ℂ) • unitVec (d := d) Y := by
    ext Z
    rw [hn, PiLp.smul_apply, smul_eq_mul, unitVec_apply]
    by_cases hz : Z = Y
    · subst Z
      rfl
    · simp [hz]
  have ha : N (A (unitVec (d := d) Y)) =
      (f Y : ℂ) • A (unitVec (d := d) Y) := by
    rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply, hy, map_smul]
  have hx := congrArg (fun ψ : Vec d L => ψ X) ha
  change N (A (unitVec (d := d) Y)) X =
    ((f Y : ℂ) • A (unitVec (d := d) Y)) X at hx
  rw [hn, PiLp.smul_apply, smul_eq_mul] at hx
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ he hx)

/-- Commutation with the occupation projector of a single spin orbital
forces its membership to agree across a nonzero entry. -/
lemma entry_orbital (p : V d L × Fin 2) {A : Op d L}
    (hc : Commute A (create p * annihilate p))
    {X Y : Occupation d L} (he : A (unitVec (d := d) Y) X ≠ 0) :
    p ∈ X ↔ p ∈ Y := by
  let f : Occupation d L → ℕ := fun Z => if p ∈ Z then 1 else 0
  have hn (ψ : Vec d L) (Z : Occupation d L) :
      (create p * annihilate p) ψ Z = (f Z : ℂ) * ψ Z := by
    rw [create_annihilate_self_apply]
    by_cases hp : p ∈ Z <;> simp [f,hp]
  have hf (Z : Occupation d L) : p ∈ Z ↔ f Z = 1 := by
    by_cases hp : p ∈ Z <;> simp [f,hp]
  rw [hf X, hf Y, entry_count (d := d) (f := f) hn hc he]

/-- Exterior commutation preserves each spin orbital separately.
Local electron conservation preserves the signed missing charge,
including configurations with doubly occupied sites. -/
theorem entry_local {A : Op d L} {Q : SetOfSites d L}
    (ho : OutsideCommute Q A) (hc : Commute A (localElectrons Q))
    {X Y : Occupation d L} (he : A (unitVec (d := d) Y) X ≠ 0) :
    adjacentOn (d := d) Q X Y := by
  constructor
  · intro x hx σ
    exact entry_orbital (d := d) (x,σ)
      ((ho x hx σ).2.mul_right (ho x hx σ).1) he
  · have h : (X.filter fun p => p.1 ∈ Q).card =
        (Y.filter fun p => p.1 ∈ Q).card :=
      entry_count (d := d) (localElectrons_apply (d := d) Q) hc he
    rw [missing, missing, h]

/-- Local doublon conservation gives the additional entry restriction
for the short interaction. -/
theorem entry_double {A : Op d L} {Q : SetOfSites d L}
    (hc : Commute A (localDoublons Q))
    {X Y : Occupation d L} (he : A (unitVec (d := d) Y) X ≠ 0) :
    ((doublons (d := d) X) ∩ Q).card =
      ((doublons (d := d) Y) ∩ Q).card := by
  rw [Finset.inter_comm (doublons (d := d) X) Q,
    Finset.inter_comm (doublons (d := d) Y) Q]
  exact entry_count (d := d) (localDoublons_apply (d := d) Q) hc he

/-- The restriction to the two spin orbitals at each site of `Q`
determines the entire configuration once its exterior is fixed. -/
theorem adjacent_card (Q : SetOfSites d L) (X : Occupation d L) :
    (Finset.univ.filter fun Y => adjacentOn (d := d) Q X Y).card ≤ 4^Q.card := by
  let R : Occupation d L := Q ×ˢ (Finset.univ : Finset (Fin 2))
  calc
    _ ≤ R.powerset.card := by
      refine Finset.card_le_card_of_injOn
        (fun Y : Occupation d L => Y ∩ R) ?_ ?_
      · intro Y _
        exact Finset.mem_powerset.mpr Finset.inter_subset_right
      · intro Y hY Z hZ hYZ
        have hy : adjacentOn (d := d) Q X Y := (Finset.mem_filter.mp hY).2
        have hz : adjacentOn (d := d) Q X Z := (Finset.mem_filter.mp hZ).2
        change Y ∩ R = Z ∩ R at hYZ
        apply Finset.ext
        rintro ⟨x,σ⟩
        by_cases hx : x ∈ Q
        · have hp : (x,σ) ∈ R :=
            Finset.mem_product.mpr ⟨hx,Finset.mem_univ σ⟩
          simpa only [Finset.mem_inter,hp,and_true] using
            (Finset.ext_iff.mp hYZ (x,σ))
        · exact (hy.1 x hx σ).symm.trans (hz.1 x hx σ)
    _ = 4^Q.card := by
      unfold R
      rw [Finset.card_powerset, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, Nat.mul_comm Q.card 2, pow_mul,
        show (2 : ℕ)^2 = 4 by norm_num]

/-- The physical entry restriction implies the charge compatibility
used in the oscillation bound. -/
lemma adjacentOn.compatible {Q : SetOfSites d L} {X Y : Occupation d L}
    (h : adjacentOn (d := d) Q X Y) :
    ExactHubbard.compatible (d := d) X Y Q := by
  refine ⟨?_,h.2⟩
  intro x hx
  unfold occupancy
  apply congrArg Finset.card
  ext σ
  simp only [Finset.mem_filter,h.1 x hx σ]

/-- A nonzero entry satisfying both conservation laws is admissible
for the restricted oscillation in the short-term price. -/
theorem entry_restricted {A : Op d L} {Q : SetOfSites d L}
    (ho : OutsideCommute Q A) (hc : Commute A (localElectrons Q))
    (hd : Commute A (localDoublons Q))
    {X Y : Occupation d L} (he : A (unitVec (d := d) Y) X ≠ 0) :
    restricted (d := d) X Y Q :=
  ⟨(entry_local ho hc he).compatible,entry_double hd he⟩

/-- Each row of the physical matrix has at most `4^Q.card` nonzero
entries, independently of the volume of the torus. -/
theorem entry_row_card {A : Op d L} {Q : SetOfSites d L}
    (ho : OutsideCommute Q A) (hc : Commute A (localElectrons Q))
    (X : Occupation d L) :
    (Finset.univ.filter fun Y => A (unitVec (d := d) Y) X ≠ 0).card ≤
      4^Q.card := by
  refine le_trans (Finset.card_le_card ?_) (adjacent_card (d := d) Q X)
  intro Y hY
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ Y,entry_local ho hc (Finset.mem_filter.mp hY).2⟩

end Clean

end FromZero
