-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalBasis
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


def interior (S : SetOfSites d L) (X : Occupation d L) :=
  ∀ z ∈ X, z.1 ∈ S

/-- Within the region, each fixed-electron sector can be traversed
by moving one electron at a time. -/
lemma transfer_all (hx : interior S X) (hy : interior S Y) (he : X.card = Y.card) :
    ∃ W : Op d L, LocalOn S W ∧ W (unitVec (d := d) X) = unitVec (d := d) Y := by
  suffices h : ∀ n : ℕ, (X \ Y).card ≤ n →
      ∃ W : Op d L, LocalOn S W ∧ W (unitVec (d := d) X) = unitVec (d := d) Y from
    h _ le_rfl
  intro n
  induction n generalizing X with
  | zero =>
    intro h
    have hs : X ⊆ Y := fun z hz => by_contra fun h' =>
      (Nat.not_lt_of_ge h) (Finset.card_pos.mpr ⟨z,Finset.mem_sdiff.mpr ⟨hz,h'⟩⟩)
    have he' := Finset.eq_of_subset_of_card_le hs he.ge
    exact ⟨1,.one,by rw [he']; rfl⟩
  | succ n ih =>
    intro h
    by_cases hs : X ⊆ Y
    · have he' := Finset.eq_of_subset_of_card_le hs he.ge
      exact ⟨1,.one,by rw [he']; rfl⟩
    have hs' : ¬ Y ⊆ X := fun h' => hs (Finset.eq_of_subset_of_card_le h' he.le).ge
    obtain ⟨a,ha,hax⟩ := Finset.not_subset.mp hs'
    obtain ⟨b,hb,hby⟩ := Finset.not_subset.mp hs
    let Z := insert a (X.erase b)
    have hx' : interior S Z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hy _ ha
      exact hx _ (Finset.mem_of_mem_erase hz)
    have he' : Z.card = Y.card := by
      have hn : a ∉ X.erase b := fun h' => hax (Finset.mem_of_mem_erase h')
      have := Finset.card_pos.mpr ⟨b,hb⟩
      unfold Z
      rw [Finset.card_insert_of_notMem hn,Finset.card_erase_of_mem hb]
      omega
    have hdecr : (Z \ Y).card ≤ n := by
      have hsd : Z \ Y = (X \ Y).erase b := by
        ext z
        simp only [Z,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
        by_cases hez : z = a
        · subst z
          simp [ha]
        simp only [hez,false_or,and_assoc]
      rw [hsd,Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hb,hby⟩)]
      omega
    obtain ⟨V,hV,hv⟩ := transfer_one (hy a ha) (hx b hb) hax hb
    obtain ⟨W,hW,hw⟩ := ih hx' he' hdecr
    exact ⟨W * V,hW.mul hV,by rw [Module.End.mul_apply,hv]; exact hw⟩

lemma single_test (hp : p.1 ∈ S) (X : Occupation d L) :
    ∃ W : Op d L, LocalOn S W ∧ ∀ Z,
      W (unitVec (d := d) Z) = if (p ∈ Z ↔ p ∈ X) then unitVec (d := d) Z else 0 := by
  have he (Z : Occupation d L) :
      (create p * annihilate p) (unitVec (d := d) Z) =
        if p ∈ Z then unitVec (d := d) Z else 0 := by
    ext Y
    rw [create_annihilate_self_apply]
    by_cases h : Y = Z
    · subst Y
      by_cases hp' : p ∈ Z <;> simp [hp']
    by_cases hp' : p ∈ Z <;> simp [hp',unitVec_apply,h]
  by_cases h : p ∈ X
  · exact ⟨_,.gen hp hp,fun Z => by simpa [h] using he Z⟩
  refine ⟨1 - create p * annihilate p,.sub .one (.gen hp hp),fun Z => ?_⟩
  rw [LinearMap.sub_apply,he]
  by_cases h' : p ∈ Z <;> simp [h,h']

lemma local_test (X : Occupation d L) (hp : interior S Y) :
    ∃ W : Op d L, LocalOn S W ∧ ∀ Z, W (unitVec (d := d) Z) =
      if (∀ z ∈ Y, z ∈ Z ↔ z ∈ X) then unitVec (d := d) Z else 0 := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨1,.one,fun Z => by simp⟩
  | @insert p Y _ ih =>
    obtain ⟨A,hA,ha⟩ := single_test (hp p (Finset.mem_insert_self _ _)) X
    obtain ⟨B,hB,hb⟩ := ih (fun z hz => hp z (Finset.mem_insert_of_mem hz))
    refine ⟨A*B,hA.mul hB,fun Z => ?_⟩
    rw [Module.End.mul_apply,hb]
    simp only [Finset.forall_mem_insert]
    split
    · rename_i h
      rw [ha]
      split
      · rename_i hv
        rw [ite_eq_left ⟨hv,h⟩]
      rename_i hv
      rw [ite_eq_right (fun h' => hv h'.1)]
    rename_i h
    rw [map_zero,ite_eq_right (fun h' => h h'.2)]

end FromZero.Leaf
