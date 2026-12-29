-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HighWitness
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

set_option maxHeartbeats 1200000 in
lemma high_realization {t : ℝ} (hs : ReferenceScales d D₀ U m b t)
    (h : TrialData D₀ Z U m p) (ht : IsEvenTorusSize L)
    (hξ : ξ ≤ b*rhoStarConst d) (hd : δ ≤ 1) (hδ : ξ + t + t ≤ δ) (hp : 0 ≤ p)
    (hh : |f.avg (chargeOp Finset.univ) / volume d U L - upper d b| ≤ ξ)
    (hf : box Z U m f Finset.univ ≤ (-p + ξ) * volume d U L) :
    Nonempty (HighWitness D₀ Z U b m p ξ δ) := by
  have hu : 160 ≤ U := by linarith only [hs.large]
  have hu' : 0 < U := by linarith only [hu]
  have hv := volume_pos d L hu'
  have hx : -p + ξ ≤ 1 := by linarith only [hδ,hd,hp,hs.price.1,hs.price.2]
  have hm := high_charge hu' hs.slope hξ hh
  have hb := periodic_reference h.applies.2.2.1 hu (by have := ht.1; omega) D₀.hc
    ((div_le_one hu').mpr h.applies.1) ⟨hs.slope.1,hs.small⟩ (high_price_pos d).le hm hx hf
  have hD := high_double h hu ⟨hs.slope.1,hs.small⟩ hm
    (hf.trans (mul_le_of_le_one_left hv.le hx))
  obtain ⟨hl,ho⟩ := high_interval hu' hs.radius hξ hh
    (hD.trans (mul_le_mul_of_nonneg_right (hs.double.trans (min_le_right _ _)) hv.le))
  obtain ⟨n,v,hr⟩ := ExactHubbard.Leaf.recorded_exists f
  have hE {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g) :=
    high_physical h (by linarith only [hu]) hs.radius hs.slope.1 (hs.double.trans (min_le_left _ _))
      hr hg hf hD ho (by linarith only [hp,hδ,hs.error,hs.near] :
        -p + ξ + projectionLoss d D₀ U + |m-kappaConst d| ≤ δ)
  refine ⟨⟨f,n,v,hr,hb,hl,ho,fun hg => hE hg,?_⟩⟩
  intro g hg
  exact high_load hu' ht hg (numbered v) ((numbered_vacancy ht.1 hu' hr hg).trans_le ho)
    ((hE hg).trans (mul_le_of_le_one_left hv.le hd))

end FromZero.Patch
