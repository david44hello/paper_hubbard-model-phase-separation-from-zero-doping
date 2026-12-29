-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.VacancyLaw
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

open ExactHubbard.Coherent ExactHubbard.Restore WeakExchange.Flex
variable {n : ℕ} {R : Recorded d L n} {I : SetOfSites d L}
    {gauge : TJConf (V d L) → ℝ}

lemma away_insert (X : Occupation d L) (hx : x ∈ A) (i : Fin 2) :
    vacant (d := d) (insert (x,i) X) \ A = vacant (d := d) X \ A := by
  ext y
  by_cases h : y = x
  · simp [h,hx]
  simp [vacant,h]

lemma away_erase (X : Occupation d L) (hx : x ∈ A) (i : Fin 2) :
    vacant (d := d) (X.erase (x,i)) \ A = vacant (d := d) X \ A := by
  ext y
  by_cases h : y = x
  · simp [h,hx]
  simp [vacant,h]

lemma test_outside (w : Region d L → ℝ) (A : SetOfSites d L) :
    OutsideCommute Aᶜ (vacancyTest (fun Y => w (Y \ A))) := by
  intro x hx i
  have h : x ∈ A := not_not.mp (mt Finset.mem_compl.mpr hx)
  constructor
  · show _ * _ = _ * _
    ext φ X
    simp only [Module.End.mul_apply,vacancy_apply,annihilate_apply,away_insert _ h]
    split <;> ring
  show _ * _ = _ * _
  ext φ X
  simp only [Module.End.mul_apply,vacancy_apply,create_apply,away_erase _ h]
  split <;> ring

lemma no_inside_holes (hr : (filled A f).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge)
    {i : Fin n} {η : TJConf (V d L)} (hη : R.waves gauge i η ≠ 0) :
    holes η \ A = holes η := by
  refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr fun x hx ha => ?_)
  have h : η x = none := by simpa [holes] using hx
  have hz := register_zero hr hg (filled_empty f ha) i
  have hv : ‖R.waves gauge i η‖^2 ≤ Exclusion.siteWt (R.waves gauge i) x := by
    rw [Exclusion.siteWt]
    have hh := Finset.single_le_sum
      (f := fun ζ : TJConf (V d L) => if ζ x = none then ‖R.waves gauge i ζ‖^2 else 0)
      (fun ζ _ => by split <;> positivity) (Finset.mem_univ η)
    rwa [ite_eq_left h] at hh
  exact (pow_pos (norm_pos_iff.mpr hη) 2).not_ge (hv.trans_eq hz)

theorem filled_law (hr : (filled A f).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) (w : Region d L → ℝ) :
    (∑ i, ∑ η, w (holes η) * ‖R.waves gauge i η‖^2) =
      f.avg (vacancyTest (fun Y => w (Y \ A))) := by
  have he := Join.run_outside (fun _ => Real.pi/2) f A.toList (test_outside w A)
    (fun _ hx hh => Finset.mem_compl.mp hh (Finset.mem_toList.mp hx))
  rw [← he,← filled,← register_holes hr hg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun η _ => ?_
  by_cases hη : R.waves gauge i η = 0
  · simp [hη]
  rw [no_inside_holes hr hg hη]

theorem pure_filled_law (hn : ‖ψ‖ = 1) (hr : (filled A (pureState (d := d) ψ hn)).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) (w : Region d L → ℝ) :
    (∑ i, ∑ η, w (holes η) * ‖R.waves gauge i η‖^2) =
      avg (d := d) ψ (fun X => w (emptySites X \ A)) := by
  rw [filled_law hr hg,pure_avg,vacancy_expect,FromZero.avg]
  exact Finset.sum_congr rfl fun X _ => mul_comm _ _

end FromZero.Patch
