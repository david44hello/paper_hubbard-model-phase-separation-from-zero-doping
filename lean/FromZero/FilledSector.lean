-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FilledSide
public import ExactHubbard.PinNumber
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

open Coherent JointState
variable {h n : ℕ} {R : Recorded d L n}

def Definite (v : Vec d L) : Prop :=
  ∃ k, v ∈ electronSector (V d L × Fin 2) k

lemma branch_definite (hv : Definite ψ) (x : V d L) (θ : ℝ) (i : Fin 3) :
    Definite (Join.branch (d := d) x θ ψ i) := by
  obtain ⟨k,hk⟩ := hv
  fin_cases i
  · refine ⟨k,?_⟩
    change Join.retain (d := d) x θ ψ ∈ _
    intro X hx
    simp [Join.retain,Join.defect_apply,hk X hx]
  · refine ⟨k+1,?_⟩
    change (Real.sin θ:ℂ) • fillUp x ψ ∈ _
    refine Submodule.smul_mem _ _ ?_
    intro X hx
    rw [fillUp_apply]
    split
    · rename_i h
      have he := Finset.card_erase_add_one h.1
      rw [hk _ (by omega),mul_zero]
    rfl
  refine ⟨k-1,?_⟩
  change (Real.sin θ:ℂ) • removeDown x ψ ∈ _
  refine Submodule.smul_mem _ _ ?_
  intro X hx
  rw [removeDown_apply]
  split
  · rename_i h
    rw [hk _ (by rw [Finset.card_insert_of_notMem h.2]; omega),mul_zero]
  rfl

lemma run_definite (θ : V d L → ℝ) (f : Ensemble d L) (xs : List (V d L))
    (hf : ∀ i, Definite (f.v i)) :
    ∀ j, Definite ((Join.run θ f xs).v j) := by
  induction xs with
  | nil => exact hf
  | cons x xs ih =>
    intro j
    let p := (Fintype.equivFin (Fin (Join.run θ f xs).n × Fin 3)).symm j
    exact branch_definite (ih p.1) x (θ x) p.2

lemma remove_definite (hv : Definite ψ) (xs : List (V d L)) :
    Definite ((xs.map fun x => annihilate (x,(1:Fin 2))).prod ψ) := by
  induction xs with
  | nil => simpa using hv
  | cons x xs ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k-1,?_⟩
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
    intro X hx
    rw [annihilate_apply]
    split
    · rfl
    rename_i h
    rw [hk _ (by rw [Finset.card_insert_of_notMem h]; omega),mul_zero]

lemma erase_definite (hv : Definite ψ) (A : SetOfSites d L) :
    Definite (Ensemble.eraseBranch (d := d) ψ A) := by
  obtain ⟨k,hk⟩ := hv
  unfold Ensemble.eraseBranch
  apply remove_definite
  refine ⟨k,?_⟩
  intro X hx
  simp [weighted,hk X hx]

theorem filled_sector (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hr : (filled A (pureState (d := d) ψ hn)).RecordedBy R)
    (gauge : TJConf (V d L) → ℝ) : SectorMixture (projectedFamily R gauge) := by
  have hi (i) : Definite (R.ψ i) := by
    obtain ⟨e,he⟩ := hr
    rw [he]
    exact erase_definite (run_definite (fun _ => Real.pi/2) (pureState (d := d) ψ hn)
      A.toList (fun _ => ⟨_,hψ⟩) (e i).1) _
  intro i
  obtain ⟨k,hk⟩ := hi i
  refine ⟨Fintype.card (V d L) - k,fun ζ hζ => ?_⟩
  have he : (emb ζ).card ≠ k := by
    have ht := card_emb ζ
    omega
  change (gauge ζ:ℂ) * R.ψ i (emb ζ) = 0
  rw [hk _ he,mul_zero]

end FromZero.Patch
