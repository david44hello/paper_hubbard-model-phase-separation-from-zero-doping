-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DirectRegister
public import FromZero.AllHoles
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

def vacancyTest (w : Region d L → ℝ) : Op d L :=
  (FixedU.diagOp (fun X => w (vacant (d := d) X))).toLinearMap

lemma vacancy_apply (w : Region d L → ℝ) (ψ : Vec d L) (X : Occupation d L) :
    vacancyTest w ψ X = (w (vacant (d := d) X) : ℂ) * ψ X := rfl

lemma vacancy_expect (w : Region d L → ℝ) (ψ : Vec d L) :
    expect (vacancyTest w) ψ = ∑ X, w (vacant (d := d) X) * ‖ψ X‖^2 :=
  Pin.expect_diag (vacancy_apply w ψ)

lemma vac_insert (X : Occupation d L) (x : V d L) (hx : (x,(0:Fin 2)) ∈ X) :
    vacant (d := d) (insert (x,(1:Fin 2)) X) = vacant (d := d) X := by
  ext y
  by_cases hy : y = x
  · simp [hy,vacant,hx]
  simp [vacant,hy]

lemma vacancy_change (w : Region d L → ℝ) (ψ : Vec d L) (x : V d L) :
    Remove.changeAt (d := d) x ψ (vacancyTest w) = 0 := by
  let T := vacancyTest w
  have hf : T (removeDown x ψ) = removeDown x (T ψ) := by
    ext Y
    simp only [T,vacancy_apply,removeDown_apply]
    split
    · rename_i h
      rw [vac_insert _ _ h.1]
      ring
    simp
  have hd : T (doubleOp x ψ) = doubleOp x (T ψ) := by
    ext Y
    simp only [T,vacancy_apply,double_apply (d := d)]
    split <;> simp
  have he : ⟪removeDown x ψ, T (removeDown x ψ)⟫_ℂ = ⟪ψ, doubleOp x (T ψ)⟫_ℂ := by
    rw [hf,← LinearMap.adjoint_inner_right,← Module.End.mul_apply,adjoint_removeDown_mul_self]
  change Remove.changeAt (d := d) x ψ T = _
  rw [Remove.change_expand,expect,expect,he,hd,← doubleOp_isSymmetric x (doubleOp x ψ),
    Remove.double_twice]
  ring

lemma vacancy_unchanged (w : Region d L → ℝ) (ψ : Vec d L) (A : SetOfSites d L) :
    Restore.mean (d := d) A ψ (vacancyTest w) = expect (vacancyTest w) ψ := by
  induction A using Finset.induction_on with
  | empty => exact Restore.mean_empty _ _
  | @insert y A hy ih =>
    rw [Restore.mean_insert hy,ih]
    simp only [vacancy_change,Finset.sum_const_zero,add_zero]

lemma test_gauged (w : Region d L → ℝ) (hp : ψ ∈ projectedSpace (V d L))
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) :
    (∑ η, w (holes η) * ‖LocalGauge.gauged gauge ψ η‖^2) =
      expect (vacancyTest w) ψ := by
  rw [vacancy_expect]
  refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) fun η => ?_
  · have hz : ψ X = 0 := hp X fun hd => hx (exists_emb_of_noDouble hd)
    simp [hz]
  simp [LocalGauge.gauged,vac_emb (d := d),mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq (gauge η),hg.sq_one]

theorem register_holes (hr : f.RecordedBy R) (hg : IsLocalGauge (torusGraph d.toNat L) gauge)
    (w : Region d L → ℝ) :
    (∑ i, ∑ η, w (holes η) * ‖R.waves gauge i η‖^2) = f.avg (vacancyTest w) := by
  simp only [Recorded.waves,fun i => test_gauged w (R.projected i) hg]
  rw [recorded_mean hr]
  have ho : OutsideCommute Finset.univ (vacancyTest w) := fun x hx =>
    (hx (Finset.mem_univ x)).elim
  exact Finset.sum_congr rfl fun i _ => (mean_inside (f.v i) ho
    (Finset.Subset.refl _)).symm.trans (vacancy_unchanged w (f.v i) _)

end FromZero.Patch
