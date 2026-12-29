-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GeometricPart
public import ExactHubbard.BondSwap
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}

/-- The two defect tags correspond to occupancies zero and two. -/
lemma mem_defects_iff_occupancy (X : Occupation d L) (t : Bool) (a : V d L) :
    (t,a) ∈ defects (d := d) X ↔
      occupancy (d := d) X a = (if t then 2 else 0) := by
  rw [occupancy_pair]
  cases t <;> by_cases h₀ : (a,0) ∈ X <;> by_cases h₁ : (a,1) ∈ X <;>
    simp [FromZero.defects,emptySites,FixedU.doublons,h₀,h₁]

/-- The entire tagged defect configuration depends only on the
occupation numbers, independently of the spins at singly occupied sites. -/
lemma defects_eq_of_occupancy {X Y : Occupation d L}
    (ho : ∀ a, occupancy (d := d) X a = occupancy (d := d) Y a) :
    defects (d := d) X = defects (d := d) Y := by
  ext ⟨t,a⟩
  rw [mem_defects_iff_occupancy,mem_defects_iff_occupancy,ho a]

/-- Represent a compatible configuration by a physical change on `Q`.
Use the spin orbitals of `Y` inside the support and those of `X`
outside it. Exterior compatibility preserves every defect of `Y`. -/
theorem represent_change {X Y : Occupation d L}
    (hc : compatible (d := d) X Y Q)
    (hd : q = true → ((doublons (d := d) X) ∩ Q).card =
      ((doublons (d := d) Y) ∩ Q).card) :
    ∃ Z, changes (d := d) Q q X Z ∧
      defects (d := d) Z = defects (d := d) Y := by
  let Z : Occupation d L :=
    (Y.filter fun p => p.1 ∈ Q) ∪ (X.filter fun p => p.1 ∉ Q)
  have hout (a : V d L) (ha : a ∉ Q) (σ : Fin 2) :
      (a,σ) ∈ X ↔ (a,σ) ∈ Z := by
    simp [Z,ha]
  have hin (a : V d L) (ha : a ∈ Q) (σ : Fin 2) :
      (a,σ) ∈ Z ↔ (a,σ) ∈ Y := by
    simp [Z,ha]
  have ho (a : V d L) :
      occupancy (d := d) Z a = occupancy (d := d) Y a := by
    by_cases ha : a ∈ Q
    · simp only [occupancy_pair,hin a ha]
    · rw [← hc.1 a ha]
      simp only [occupancy_pair,hout a ha]
  have hz : defects (d := d) Z = defects (d := d) Y :=
    defects_eq_of_occupancy (d := d) ho
  refine ⟨Z,⟨⟨hout,?_⟩,?_⟩,hz⟩
  · refine hc.2.trans ?_
    have he : Y.filter (fun p => p.1 ∈ Q) =
        Z.filter (fun p => p.1 ∈ Q) := by
      ext ⟨a,σ⟩
      by_cases ha : a ∈ Q
      · simp [ha,hin a ha σ]
      · simp [ha]
    rw [missing,missing,he]
  · intro hq
    rw [← extract_doubles (d := d) Z,hz,extract_doubles]
    exact hd hq

/-- Exchanging the two sites fixes every exterior spin orbital.
The swap permutes both the local electrons and the local doublons,
including the case of coincident endpoints. -/
theorem exchange_change (X : Occupation d L) (x y : V d L) :
    changes (d := d) {x,y} true X (exchanged (d := d) X x y) := by
  have hs (a : V d L) :
      Equiv.swap x y a ∈ ({x,y} : SetOfSites d L) ↔
        a ∈ ({x,y} : SetOfSites d L) := by
    by_cases hx : a = x
    · subst a
      simp
    by_cases hy : a = y
    · subst a
      simp
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  refine ⟨⟨?_,?_⟩,fun _ => ?_⟩
  · intro a ha σ
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
    rw [exchange_mem,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  · have he : (X.filter fun p => p.1 ∈ ({x,y} : SetOfSites d L)).card =
        ((exchanged (d := d) X x y).filter fun p =>
          p.1 ∈ ({x,y} : SetOfSites d L)).card := by
      refine Finset.card_equiv
        (Equiv.prodCongr (Equiv.swap x y) (Equiv.refl (Fin 2))) ?_
      rintro ⟨a,σ⟩
      simp only [Finset.mem_filter,Equiv.prodCongr_apply,Prod.map_apply,
        Equiv.refl_apply,exchange_mem,Equiv.swap_apply_self,hs]
    rw [missing,missing,he]
  · refine Finset.card_equiv (Equiv.swap x y) fun a => ?_
    simp only [Finset.mem_inter,FixedU.doublons,Finset.mem_filter,
      Finset.mem_univ,true_and,exchange_mem,Equiv.swap_apply_self,hs]

end FromZero.Record
