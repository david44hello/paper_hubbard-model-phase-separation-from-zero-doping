-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalColumn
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


lemma exterior_extension (ho : OutsideCommute S A) (ho' : OutsideCommute S B)
    (he : ∀ Z, interior S Z → A (unitVec (d := d) Z) = B (unitVec (d := d) Z))
    (X : Occupation d L) :
    A (unitVec (d := d) X) = B (unitVec (d := d) X) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : interior S X
    · exact he X h
    unfold interior at h
    push Not at h
    obtain ⟨p,hp,hx⟩ := h
    have h₁ := ih (X.erase p) (Finset.erase_ssubset hp)
    have h₂ := congrArg (fun z => create p z) h₁
    have hc (T : Op d L) (hh : OutsideCommute S T) :
        Commute T (create p) := (hh p.1 hx p.2).2
    rw [← Module.End.mul_apply,← (hc A ho).eq,Module.End.mul_apply,
      ← Module.End.mul_apply (create p) B,← (hc B ho').eq,Module.End.mul_apply,
      creation (Finset.notMem_erase p X),Finset.insert_erase hp,map_smul,map_smul] at h₂
    exact smul_right_injective _ (sign_ne _ _) h₂

lemma local_reconstruction (ho : OutsideCommute S A) (hc : Commute A (localElectrons S)) :
    ∃ W : Op d L, LocalOn S W ∧
      ∀ Z, interior S Z → W (unitVec (d := d) Z) = A (unitVec (d := d) Z) := by
  have h (X : Occupation d L) :
      ∃ W : Op d L, LocalOn S W ∧ ∀ Z, interior S Z →
        W (unitVec (d := d) Z) =
          if Z = X then A (unitVec (d := d) Z) else 0 := by
    by_cases hx : interior S X
    · obtain ⟨B,hB,hb⟩ := local_column ho hc hx
      obtain ⟨P,hP,hp⟩ := local_projector hx
      refine ⟨B*P,hB.mul hP,fun Z hz => ?_⟩
      rw [Module.End.mul_apply,hp Z hz]
      by_cases he : Z = X
      · subst Z
        simpa using hb
      simp [he]
    refine ⟨0,.zero,fun Z hz => ?_⟩
    have hne : Z ≠ X := fun he => hx (he ▸ hz)
    simp [hne]
  choose W hW he using h
  refine ⟨∑ X, W X,LocalOn.finset_sum _ _ (fun X _ => hW X),fun Z hz => ?_⟩
  rw [LinearMap.sum_apply]
  simp [he _ Z hz]

/-- Conversely, exterior commutation and local conservation suffice
for membership in the algebra of local number-conserving operators. -/
theorem local_of_commute (ho : OutsideCommute S A) (hc : Commute A (localElectrons S)) :
    LocalOn S A := by
  obtain ⟨W,hW,he⟩ := local_reconstruction ho hc
  have h : W = A := by
    apply LinearMap.ext
    intro ψ
    ext X
    rw [occupation_action_sum W,occupation_action_sum A]
    refine Finset.sum_congr rfl fun Y _ => ?_
    change W (unitVec (d := d) Y) X * ψ Y = A (unitVec (d := d) Y) X * ψ Y
    rw [exterior_extension hW.outside ho he]
  exact h ▸ hW

end FromZero.Leaf
