-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HighProjection
public import FixedU.ComplexOccupancy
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

def loadCeiling (d : Dim) := 1 + d.toReal + (kappaConst d+1) * rhoStarConst d

lemma load_ceiling_pos (d : Dim) : 0 < loadCeiling d := by
  have := Sec1.dim_toReal_pos d
  have := Sec1.kappaConst_pos d
  have := Sec1.rhoStarConst_pos d
  unfold loadCeiling
  positivity

lemma high_singlets (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g₀) (v : Recorded d L n) :
    singlets d Finset.univ (amplitudes g₀ v.ψ) ≤ d.toReal * torusSites d L := by
  rw [← singlets_register]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    singlets_linear ht Finset.univ (v.waves g₀ i)
  have hn (i) : nsq (v.waves g₀ i) = ‖v.ψ i‖^2 :=
    LocalGauge.nsq_gauged hg.sq_one (v.projected i)
  simp only [hn,sites_card,← Finset.mul_sum,v.unit,mul_one] at he
  exact he

theorem high_load (hu : 0 < U) (ht : IsEvenTorusSize L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g₀) (v : Recorded d L n)
    (ho : occupation d Finset.univ (amplitudes g₀ v.ψ) ≤ rhoStarConst d * volume d U L)
    (he : surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
      (amplitudes g₀ v.ψ) ≤ volume d U L) :
    Reference.load (polaronR d U) Finset.univ g₀ v ≤
      loadCeiling d * vol d (polaronR d U) (Finset.univ : Region d L) := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hs := div_le_div_of_nonneg_right (high_singlets ht hg v) (pow_pos hR d.toNat).le
  have hd := Sec1.dim_toReal_pos d
  have hK := Sec1.kappaConst_pos d
  have hx := Sec1.exchangeDensity_pos d
  have hq : 0 ≤ exchangeDensity d.toNat / d.toReal *
      ((bonds d L Finset.univ).card / (2:ℝ)) / polaronR d U^d.toNat := by positivity
  have h₁ := mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ kappaConst d+1)
  rw [surfaceEnergy,amplitudes_unit (g := g₀) (d := d) (L := L) hg.sq_one v,mul_one,sub_div] at he
  rw [Reference.load,loadCeiling,GlueAverage.vol_univ]
  simp only [volume,div_eq_mul_inv] at hs he hq h₁ ⊢
  linarith only [hs,he,hq,h₁]

end FromZero.Patch
