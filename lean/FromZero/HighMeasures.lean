-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.AveragedDefect
public import FromZero.CubicBudget
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open FixedU.Marginal Join Restore
variable {d : Dim} {L n : ℕ} [NeZero L] {U δ ξ : ℝ}
    {r : Recorded d L n} {f : Ensemble d L} {g : TJConf (V d L) → ℝ}

theorem torus_read (hL : 4 ≤ L) (hU : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (m : ℝ) :
    surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g (numbered r).ψ) =
      projectedEnergy r U (exchangeDensity d.toNat) m Finset.univ := by
  change surfaceEnergy d _ _ _ (projectedFamily (numbered r) g) = _
  rw [records_surface hg hL hU (numbered_records hr g) hr,projectedEnergy,
    atom_layer _ _ _ _ (fun x _ => projected_D r x)]
  simp only [boundary,Finset.compl_univ,Finset.product_empty,Finset.filter_empty,
    Finset.card_empty,Nat.cast_zero,mul_zero,zero_div,sub_zero,
    Restore.incident,Finset.mem_univ,true_or,ite_true,localVacancies,avg_sum,vacancy_eq hr]
  ring

theorem torus_reprice (hL : 4 ≤ L) (hU : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (m m' : ℝ) :
    surfaceEnergy d (polaronR d U) m' Finset.univ (amplitudes g (numbered r).ψ) =
      surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g (numbered r).ψ) +
        (m-m') * f.avg (localVacancies Finset.univ) := by
  change surfaceEnergy d _ _ _ (projectedFamily (numbered r) g) =
    surfaceEnergy d _ _ _ (projectedFamily (numbered r) g) + _
  rw [records_surface hg hL hU (numbered_records hr g) hr,
    records_surface hg hL hU (numbered_records hr g) hr]
  ring

def vacancyDensity (U : ℝ) (f : Ensemble d L) :=
  f.avg (localVacancies Finset.univ) / volume d U L

open RefCells

theorem numbered_vacancy (hL : 4 ≤ L) (hp : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    occupation d Finset.univ (amplitudes g (numbered r).ψ) = f.avg (localVacancies Finset.univ) := by
  have h := torus_reprice hL hp hr hg 0 1
  unfold surfaceEnergy at h
  linarith only [h]

theorem translated_density (ht : IsEvenTorusSize L) (hp : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (Y : Region d L) :
    (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (ensemble g hu (numbered r) t)) =
      vol d (polaronR d U) Y * vacancyDensity U f := by
  let s := numbered r
  let F := fun t => amplitudes g (s.shift hu t).ψ
  change (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (F t)) = _
  have hc : ∀ t, occupation d Y (F t) = ∑ i, occupation d Y ((s.shift hu t).waves g i) :=
    fun t => (occupation_register Y (F t)).symm
  have hb : (∑ i, occupation d Finset.univ (s.waves g i)) = f.avg (localVacancies Finset.univ) :=
    (occupation_register Finset.univ (amplitudes g s.ψ)).trans
      (numbered_vacancy ht.1 hp hr hg)
  have hm (i) : (Outside.unifSiteLaw d L).mean (fun t => occupation d Y ((s.shift hu t).waves g i)) =
      Y.card / (torusSites d L:ℝ) * occupation d Finset.univ (s.waves g i) :=
    Spin.mean_occupation hg hu (s.projected i) Y
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hp) _)
  have he := Spin.fraction_vol Y (polaronR d U)
  rw [GlueAverage.vol_univ] at he
  simp_rw [hc,Law.mean_sum,hm]
  rw [← Finset.mul_sum,hb,← he,mul_assoc,vacancyDensity]
  exact congrArg (fun y : ℝ => (Y.card:ℝ) / torusSites d L * y)
    (mul_div_cancel₀ (f.avg (localVacancies Finset.univ)) hv.ne').symm

theorem shifted_occupation (ht : IsEvenTorusSize L) (hp : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {u : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (t : V d L) :
    occupation d Finset.univ (ensemble g hu (numbered r) t) = f.avg (localVacancies Finset.univ) := by
  rw [← numbered_vacancy ht.1 hp hr hg]
  unfold ensemble Recorded.shift
  rw [count_measured hg,pull_count,count_measured hg]

theorem surface_fraction {L n q m l : ℕ} [NeZero L] {w η τ : ℝ}
    (ht : IsEvenTorusSize L) (hU : 0 < U)
    {r : Recorded .d3 L n} {f : Ensemble .d3 L} (hr : f.RecordedBy r)
    {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L (polaronR .d3 U) w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hτ : 0 < τ) (hv : WeakExchange.Geometry.ValidCellParams L m l)
    (hξ : 0 ≤ ξ)
    (ho : f.avg (localVacancies Finset.univ) ≤ rhoStarConst .d3 * volume .d3 U L)
    (he : surfaceEnergy .d3 (polaronR .d3 U) (kappaConst .d3) Finset.univ
      (amplitudes g (numbered r).ψ) ≤ δ * volume .d3 U L)
    (h : ∀ [Flex.Mesh], ∀ {ι : Type} [Fintype ι] (y : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι),
      nsq y = 1 → occupation .d3 Finset.univ y ≤ rhoStarConst .d3 * volume .d3 U L →
      surfaceEnergy .d3 (polaronR .d3 U) (kappaConst .d3) Finset.univ y ≤ δ*volume .d3 U L →
      mixBad l K τ η (coord y) Finset.univ ≤ ξ*volume .d3 U L)
    (O : Region .d3 L) :
    surfaceMean q O (badFraction hv hτ q K η (ensemble g hu (numbered r))) ≤ ξ := by
  apply surfaceMean_le hξ
  intro a ha
  refine average_defect ht r hg hu D K hL hk hK (polaronR_pos .d3 hU) hτ hv ?_
    (Finset.mem_filter.mp ha).1
  intro inst t
  rw [GlueAverage.vol_univ]
  refine h _ (amplitudes_unit (g := g) (d := .d3) (L := L) hg.sq_one ((numbered r).shift hu t))
    ((shifted_occupation ht hU hr hg hu t).trans_le ho) ?_
  exact (pull_energy (d := .d3) (g := g) ht.1 hU hg (hu t) (numbered r) _).trans_le he

end ExactHubbard.Coherent
