-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RadiusTarget
public import ExactHubbard.FullSplice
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


lemma creation (hp : p ∉ X) :
    create p (unitVec (d := d) X) =
      (jwSign p X : ℂ) • unitVec (d := d) (insert p X) := by
  ext Z
  rw [create_apply,PiLp.smul_apply,smul_eq_mul,unitVec_apply (insert p X)]
  by_cases h : Z = insert p X
  · subst Z
    simp [hp,unitVec_apply]
  rw [ite_eq_right h,mul_zero]
  split
  · rename_i hz
    have he : Z.erase p ≠ X := fun e => h (by rw [← e,Finset.insert_erase hz])
    simp [unitVec_apply,he]
  exact rfl

lemma deletion (hp : p ∈ X) :
    annihilate p (unitVec (d := d) X) =
      (jwSign p (X.erase p) : ℂ) • unitVec (d := d) (X.erase p) := by
  ext Z
  rw [annihilate_apply,PiLp.smul_apply,smul_eq_mul,unitVec_apply (X.erase p)]
  by_cases he : Z = X.erase p
  · subst Z
    simp [unitVec_apply,Finset.insert_erase hp]
  rw [ite_eq_right he,mul_zero]
  split
  · exact rfl
  rename_i hz
  have hne : insert p Z ≠ X := fun e => he (by rw [← e,Finset.erase_insert hz])
  simp [unitVec_apply,hne]

lemma sign_ne (p : V d L × Fin 2) (X : Occupation d L) : (jwSign p X : ℂ) ≠ 0 := by
  have hh : (jwSign p X : ℂ) * (jwSign p X : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,jwSign_mul_self,Complex.ofReal_one]
  exact left_ne_zero_of_mul_eq_one hh

lemma transfer_one (ha : a.1 ∈ S) (hb : b'.1 ∈ S) (hna : a ∉ X) (hxb : b' ∈ X) :
    ∃ W : Op d L, LocalOn S W ∧
      W (unitVec (d := d) X) = unitVec (d := d) (insert a (X.erase b')) := by
  let z := (jwSign b' (X.erase b') : ℂ) * (jwSign a (X.erase b') : ℂ)
  have hz : z ≠ 0 := mul_ne_zero (sign_ne _ _) (sign_ne _ _)
  refine ⟨z⁻¹ • (create a * annihilate b'),.smul _ (.gen ha hb),?_⟩
  have he : a ∉ X.erase b' := fun h => hna (Finset.mem_of_mem_erase h)
  rw [LinearMap.smul_apply,Module.End.mul_apply,deletion hxb,map_smul,
    creation he,smul_smul (jwSign b' (X.erase b') : ℂ),inv_smul_smul₀ hz]

end FromZero.Leaf
