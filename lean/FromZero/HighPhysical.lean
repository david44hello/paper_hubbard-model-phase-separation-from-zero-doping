-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HighMass
public import FromZero.HighLoad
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

def projectionLoss (d : Dim) (D₀ : Setup) (U : ℝ) :=
  2 * (D₀.C/U) + 272 * (d.toNat:ℝ) * (4 * highMoment d D₀ / U) +
    2 * (localRate d D₀.C₀ / polaronR d U ^ d.toNat)

lemma radius_tends (d : Dim) : Tendsto (polaronR d) atTop atTop := by
  have ht := (FixedU.size_large d).comp FixedU.small_exchange
  exact ht.congr fun U => by
    simp [Function.comp_apply,show 4 / exchangeJ U = U from exchange_of_inverse U]

lemma projection_limit (d : Dim) (D₀ : Setup) :
    Tendsto (projectionLoss d D₀) atTop (𝓝 0) := by
  have hr := (tendsto_pow_atTop (n := d.toNat) (by cases d <;> decide)).comp
    (radius_tends d)
  have h₁ : Tendsto (fun U : ℝ => D₀.C/U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun U : ℝ => 4 * highMoment d D₀ / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₃ : Tendsto (fun U : ℝ => localRate d D₀.C₀ / polaronR d U ^ d.toNat)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  unfold projectionLoss
  simpa only [mul_zero,add_zero] using
    (((h₁.const_mul 2).add (h₂.const_mul (272 * (d.toNat:ℝ)))).add (h₃.const_mul 2))

theorem high_physical (h : TrialData D₀ Z U m p) (hu : 160 ≤ U)
    (hp : 1 ≤ polaronR d U) (hm : 0 ≤ m) (hlim : 4 * highMoment d D₀ / U ≤ 1)
    (hr : f.RecordedBy P₀) (hg : IsLocalGauge (torusGraph d.toNat L) g₀)
    (hf : box Z U m f Finset.univ ≤ ξ * volume d U L)
    (hd : (∑ x, doublePrice U f x) ≤ 4 * highMoment d D₀ / U * volume d U L)
    (ho : f.avg (localVacancies Finset.univ) ≤ rhoStarConst d * volume d U L)
    (hz : ξ + projectionLoss d D₀ U + |m-kappaConst d| ≤ δ) :
    surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
      (amplitudes g₀ (numbered P₀).ψ) ≤ δ * volume d U L := by
  have hl := Nat.le_of_dvd (NeZero.pos L) h.applies.2.1
  have hU : 0 < U := by linarith only [hu]
  have hv := volume_pos d L hU
  have hvac : 0 ≤ f.avg (localVacancies Finset.univ) := by
    rw [localVacancies,avg_sum]
    exact Finset.sum_nonneg fun _ _ => Join.avg_empty _ _
  have hc := ho.trans (mul_le_of_le_one_left hv.le (Sec1.rhoStar_lt_one d).le)
  have hD : f.avg (D d L) ≤ volume d U L := by
    have hpos : 0 ≤ f.avg (D d L) := by
      rw [D,avg_sum]
      exact Finset.sum_nonneg fun _ _ => Join.avg_double _ _
    rw [double_total] at hd
    exact (le_mul_of_one_le_left hpos (one_le_pow₀ hp)).trans
      (hd.trans (mul_le_of_le_one_left hv.le hlim))
  have hs := mul_le_mul_of_nonneg_left (add_le_add hc hD)
    (show 0 ≤ localRate d D₀.C₀ / polaronR d U ^ d.toNat by
      have := D₀.hc
      unfold localRate
      positivity)
  have ht := mul_le_mul (le_abs_self (m-kappaConst d)) hc hvac (abs_nonneg _)
  rw [torus_reprice hl hU hr hg m]
  unfold projectionLoss at hz
  linarith only [hf,hs,ht,mul_le_mul_of_nonneg_right hz hv.le,
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 272 * (d.toNat:ℝ)),
    projected_whole h (by linarith only [hu]) hm hr hg]

end FromZero.Patch
