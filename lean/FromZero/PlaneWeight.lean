-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneZone
public import FromZero.ActiveMass
public import FromZero.CubicReduction
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FromZero FromZero.Labels FromZero.Leaf FromZero.Patch
open Join Restore Coherent Absorb CellSurface
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {ψ : Vec .d2 L} {P : Recorded .d2 L n} {f : Ensemble .d2 L}

def weightFactor := 1+4*rhoStarConst .d2

lemma weightFactor_pos : 0 < weightFactor := by
  have := Sec1.rhoStarConst_pos .d2
  unfold weightFactor
  positivity

def layerWeight (s : G.Record) (U : ℝ) (v : CWave .d2 L) :=
  weightFactor * Outside.cubeWeight G.grid (exchangeJ U) (Flex.normWave v) (nearCubes G s)

variable {A T : Region .d2 L} {v : CWave .d2 L}

lemma card_layerWeight (hU : 0 < U) (s : G.Record) (v : CWave .d2 L) :
    ((nearCubes G s).card:ℝ)*nsq v ≤ G.layerWeight s U v := by
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hh := Outside.card_mul_nsq_le_cubeWeight G.grid hJ (Flex.normWave v) (nearCubes G s)
  rw [Flex.normWave_nsq] at hh
  exact hh.trans (le_mul_of_one_le_left (Outside.cubeWeight_nonneg G.grid hJ _ _)
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Sec1.rhoStarConst_pos .d2).le)))

lemma occ_layerWeight (hU : 0 < U) (he : R = polaronR .d2 U)
    (ht : T ⊆ nearCubes G s)
    (h : occupation .d2 A (Flex.normWave v) ≤
      (2 : ℝ) ^ Dim.d2.toNat * rhoStarConst .d2 *
        WeakExchange.width .d2 (exchangeJ U) G.q ^ Dim.d2.toNat *
        Outside.cubeWeight G.grid (exchangeJ U) (Flex.normWave v) T) :
    occupation .d2 A v ≤ ((G.q:ℝ)/R)^2 * G.layerWeight s U v := by
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hw : WeakExchange.width .d2 (exchangeJ U) G.q = (G.q:ℝ)/R := by
    rw [WeakExchange.width,he,exchangeJ,div_div_eq_mul_div]
    congr 2
    ring
  rw [Flex.normWave_occ, hw, Exterior.weight_eq] at h
  rw [layerWeight,Exterior.weight_eq]
  have hρ := Sec1.rhoStarConst_pos .d2
  have hR : 0 < R := he.symm ▸ HubbardSurface.polaronR_pos .d2 hU
  have ht' := mul_le_mul_of_nonneg_left (Absorb.cubeWeight_mono G.grid hJ (Flex.normWave v) ht)
    (by positivity : 0 ≤ (2 : ℝ) ^ Dim.d2.toNat * rhoStarConst .d2 * ((G.q:ℝ)/R) ^ Dim.d2.toNat)
  refine (h.trans ht').trans ?_
  exact le_of_eq_of_le (by ring : (2:ℝ)^2 * rhoStarConst .d2 * ((G.q:ℝ)/R)^2 *
    Absorb.cubeWeight G.grid (exchangeJ U) (Flex.normWave v) (nearCubes G s) =
    ((G.q:ℝ)/R)^2 * ((4*rhoStarConst .d2) *
    Absorb.cubeWeight G.grid (exchangeJ U) (Flex.normWave v) (nearCubes G s)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Absorb.cubeWeight_nonneg G.grid hJ _ _)) (sq_nonneg _))

lemma support_layerWeight {π : Law (Region .d2 L)}
    (hU : 0 < U) (he : R = polaronR .d2 U) (hRq : R ≤ (G.q:ℝ))
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) (t : Draw .d2 G.q)
    (hloc : ∀ I, 0 < π.weight I → NearDense G s r I)
    (hP : (filled (voidSide G s t) f).RecordedBy P) (hg : IsLocalGauge (torusGraph 2 L) g)
    (i : Fin n) (hA : ∀ x ∈ A, extProfile π x ≠ 0) :
    let y := coord (family P g) i
    occupation .d2 (thicken .d2 R A) y ≤ ((G.q:ℝ)/R)^2 * G.layerWeight s U y := by
  intro y
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hR : 0 < R := he.symm ▸ HubbardSurface.polaronR_pos .d2 hU
  refine G.occ_layerWeight hU he (active_near hr hM hloc t) (Outside.occupation_thicken_le_extNonVoidCubes
    G.grid (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) hJ hR.le hRq π (b := 1) hA ?_).1
  intro η hη
  refine active_fits G hP hg zero_lt_one η ?_
  intro eq
  exact hη (by simp [y,Flex.normWave,coord,eq])

end ExactHubbard.Layout
