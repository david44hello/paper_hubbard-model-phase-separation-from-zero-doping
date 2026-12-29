-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProjectedTarget
public import ExactHubbard.MixedScale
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

def family (R : Recorded d L n) (gauge : TJConf (V d L) → ℝ)
    (a : TJConf (V d L)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => R.waves gauge i a

lemma register_unit (R : Recorded d L n) (hg : IsLocalGauge (torusGraph d.toNat L) gauge) :
    nsq (family R gauge) = 1 := by
  rw [← sum_mass]
  exact (Finset.sum_congr rfl fun i _ =>
    LocalGauge.nsq_gauged hg.sq_one (R.projected i)).trans R.unit

lemma register_vacancy (hr : f.RecordedBy R) (hg : IsLocalGauge (torusGraph d.toNat L) gauge)
    (x : V d L) :
    (∑ i, Exclusion.siteWt (R.waves gauge i) x) = f.avg (emptyOp x) := by
  rw [← vacancy_eq hr]
  exact Finset.sum_congr rfl fun i _ => (gauged_empty (R.projected i) hg.sq_one x).symm

lemma register_zero (hr : f.RecordedBy R) (hg : IsLocalGauge (torusGraph d.toNat L) gauge)
    (hx : f.avg (emptyOp x) = 0) (i : Fin n) :
    Exclusion.siteWt (R.waves gauge i) x = 0 := by
  have he := (register_vacancy hr hg x).trans hx
  refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp he i (Finset.mem_univ i)
  exact fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

lemma register_occupation (hr : f.RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) (A : SetOfSites d L) :
    ∑ i, occupation d A (R.waves gauge i) = f.avg (localVacancies A) := by
  have he : f.avg (localVacancies A) = (projectedEnsemble R).avg (localVacancies A) := by
    simp only [localVacancies,avg_sum,vacancy_eq hr]
  rw [he]
  exact Finset.sum_congr rfl fun i _ => (occupation_gauge A (R.projected i) hg.sq_one).symm

theorem active_register (hu : 0 < U) (hr : f.RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) (h : Gap (d := d) I B)
    (hc : ∀ x ∈ B, f.avg (emptyOp x) = 0) (m : ℝ) :
    (∑ i, activeExterior d (polaronR d U) m Iᶜ Bᶜ (R.waves gauge i)) ≤
      projectedEnergy R U (exchangeDensity d.toNat) m (I ∪ B)ᶜ +
      (boundary d L (I ∪ B)).card / (polaronR d U)^d.toNat := by
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    masked_exterior h (HubbardSurface.polaronR_pos d hu)
      (fun x hx => register_zero hr hg (hc x hx) i) m
  have hn (i) : nsq (R.waves gauge i) = ‖R.ψ i‖^2 :=
    LocalGauge.nsq_gauged hg.sq_one (R.projected i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hn,← Finset.mul_sum,
    R.unit,mul_one] at hi
  let T := layerTest (d := d) U (exchangeDensity d.toNat) m (I ∪ B)ᶜ
  have he : (projectedEnsemble R).avg T = projectedEnergy R U (exchangeDensity d.toNat) m (I ∪ B)ᶜ := by
    unfold T
    rw [layer_avg,projectedEnergy,atom_layer _ _ _ _ (fun x _ => projected_D R x)]
    unfold Coherent.layerEnergy
    ring
  refine hi.trans_eq (congrArg (· + _) ?_)
  rw [← he,Ensemble.avg]
  simp only [T,projectedEnsemble,fun i => layer_local hu h (R.projected i) hg m,
    Finset.sum_sub_distrib,Recorded.waves]
  rfl

end FromZero.Patch
