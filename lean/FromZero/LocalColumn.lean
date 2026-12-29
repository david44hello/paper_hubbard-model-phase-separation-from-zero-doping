-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalUnit
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open FixedU.BeforeCut HubbardCoexistence.Phys Clean
variable {S : SetOfSites d L} {p a b' : V d L × Fin 2} {A B : Op d L}
    {Y : Occupation d L}


lemma local_projector (hx : interior S X) :
    ∃ W : Op d L, LocalOn S W ∧ ∀ Z, interior S Z →
      W (unitVec (d := d) Z) = if Z = X then unitVec (d := d) Z else 0 := by
  have hint : interior S (Swap.sites (d := d) S) := fun z hz => (Finset.mem_product.mp hz).1
  obtain ⟨W,hw,he⟩ := local_test X hint
  refine ⟨W,hw,fun Z hz => ?_⟩
  have eq : (∀ z ∈ Swap.sites (d := d) S, z ∈ Z ↔ z ∈ X) ↔ Z = X := by
    constructor
    · intro hg
      ext z
      constructor
      · exact fun h => (hg z (Finset.mem_product.mpr ⟨hz _ h,Finset.mem_univ _⟩)).mp h
      exact fun h => (hg z (Finset.mem_product.mpr ⟨hx _ h,Finset.mem_univ _⟩)).mpr h
    · rintro rfl
      exact fun _ _ => Iff.rfl
  simp only [he,eq]

lemma interior_output (ho : OutsideCommute S A) (hc : Commute A (localElectrons S))
    (hx : interior S X) (hne : A (unitVec (d := d) X) Y ≠ 0) :
    interior S Y ∧ X.card = Y.card := by
  have h := entry_local ho hc hne
  have hy : interior S Y := by
    rintro ⟨z,σ⟩ hz
    change z ∈ S
    by_contra hnot
    exact hnot (hx _ ((h.1 z hnot σ).mp hz))
  have hh := entry_count (d := d) (localElectrons_apply (d := d) S) hc hne
  rw [Finset.filter_eq_self.mpr hy,Finset.filter_eq_self.mpr hx] at hh
  exact ⟨hy,hh.symm⟩

lemma local_column (ho : OutsideCommute S A) (hc : Commute A (localElectrons S))
    (hx : interior S X) :
    ∃ W : Op d L, LocalOn S W ∧ W (unitVec (d := d) X) = A (unitVec (d := d) X) := by
  let f := A (unitVec (d := d) X)
  have hw (Y : Occupation d L) :
      ∃ W : Op d L, LocalOn S W ∧
        W (unitVec (d := d) X) = f Y • unitVec (d := d) Y := by
    by_cases h : f Y = 0
    · exact ⟨0,.zero,by rw [h,zero_smul]; rfl⟩
    obtain ⟨hy,he⟩ := interior_output ho hc hx h
    obtain ⟨W,hW,hw⟩ := transfer_all hx hy he
    exact ⟨f Y • W,.smul _ hW,by rw [LinearMap.smul_apply,hw]⟩
  choose W hW he using hw
  refine ⟨∑ Y, W Y,LocalOn.finset_sum _ _ (fun Y _ => hW Y),?_⟩
  rw [LinearMap.sum_apply]
  simp_rw [he]
  change ∑ Y, f Y • unitVec (d := d) Y = f
  ext Z
  simp [WithLp.ofLp_sum,smul_eq_mul,unitVec_apply,mul_ite]

end FromZero.Leaf
