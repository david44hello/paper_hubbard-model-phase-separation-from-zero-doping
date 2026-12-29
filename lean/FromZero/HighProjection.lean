-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HighMeasures
public import FromZero.HighReference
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

open Coherent Restore FixedU.Marginal
variable {D₀ : Setup} {m p b η δ ξ H : ℝ} {n : ℕ}
    {P₀ : Recorded d L n} {g₀ : TJConf (V d L) → ℝ}

lemma layer_whole (hz : Z.good U C ε r) (f : Ensemble d L) (m : ℝ) :
    layerEnergy Z U m f Finset.univ = box Z U m f Finset.univ := by
  have ht : touches Z U f Finset.univ = ∑ S, termPrice Z U f S := by
    refine Finset.sum_congr rfl fun S _ => ?_
    split
    · rename_i h
      have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        Finset.disjoint_left.mp h hx (Finset.mem_univ x)
      rw [hS,empty_term hz f]
    rfl
  simp only [layerEnergy,box,ht,show (Finset.univ : SetOfSites d L).powerset =
    Finset.univ by ext; simp,Restore.incident,Finset.mem_univ,true_or,ite_true]

lemma double_total (U : ℝ) (f : Ensemble d L) :
    ∑ x, doublePrice U f x = polaronR d U^2 * f.avg (D d L) := by
  rw [D,avg_sum,Finset.mul_sum]
  rfl

lemma projected_whole (h : TrialData D₀ Z U m p) (hu : 24 ≤ U)
    (hm : 0 ≤ m) (hr : f.RecordedBy P₀) (hg : IsLocalGauge (torusGraph d.toNat L) g₀) :
    surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g₀ (numbered P₀).ψ) ≤
      box Z U m f Finset.univ + 2 * (D₀.C/U) * volume d U L +
      272 * (d.toNat:ℝ) * (∑ x, doublePrice U f x) +
      localRate d D₀.C₀ / polaronR d U^d.toNat *
        (f.avg (localVacancies Finset.univ) + f.avg (D d L)) := by
  have hl := Nat.le_of_dvd (NeZero.pos L) h.applies.2.1
  have hreg : regionVol (d := d) U (L := L) Finset.univ = volume d U L :=
    GlueAverage.vol_univ d L _
  have he := project_layer (A := Finset.univ) h.applies.2.2.1 hu D₀.hc hm
    (by omega) hr (Finset.subset_univ _) (by linarith only [(abs_le.mp h.close).1])
  rw [torus_read hl (by linarith only [hu] : 0 < U) hr hg,double_total]
  rw [layer_whole h.applies.2.2.1,hreg,count_sum,avg_plus] at he
  change _ ≤ _ + _ + _ * _ * _ * f.avg (D d L) + _ * (_ + f.avg (D d L)) at he
  linarith only [he]

end FromZero.Patch
