-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DenseMarks
public import HubbardCoexistence.Phys.PinnedHubbard.Observables
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open WeakExchange.Absorb Whitney HubbardCoexistence.Phys
variable {I : SetOfSites d L} {r m : ℕ} {y : V d L}

variable {h : ℕ} {ψ : Vec d L}

lemma expect_charge (I : SetOfSites d L) (ψ : Vec d L) :
    expect (chargeOp (d := d) I) ψ = avg (d := d) ψ (missing (d := d) I) := by
  have he : chargeOp (d := d) I =
      smoothCharge (d := d) (fun x => if x ∈ I then 1 else 0) := by
    simp [smoothCharge,chargeOp,localVacancies,localDoublons,ite_smul,Finset.sum_sub_distrib]
  rw [he]
  refine (Pin.expect_diag (w := missing (d := d) I) ?_).trans ?_
  · intro X
    rw [charge_diagonal,diag_apply,sharp_signed]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem charge_floor (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0) (ha : allowed (defects (d := d) X))
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M) :
    (1-2*b) * rhoStarConst d * interiorVolume G U t ≤
      missing (d := d) I X + crossFactor d * selected (collar G t) X := by
  have hm₁ := (dense_marks hu hg hb ht hX).trans (marks_inside hi hm X)
  have hm₂ := (abs_le.mp (cut_charge (dense_cut hi hr hm) ha)).1
  linarith only [hm₁,hm₂]

theorem dense_charge (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M) :
    (1-2*b) * rhoStarConst d * interiorVolume G U t ≤
      expect (chargeOp (d := d) I) ψ + crossFactor d * avg (d := d) ψ (selected (collar G t)) := by
  rw [expect_charge,← Clean.avg_times,← Clean.avg_plus]
  refine (avg_constant hn _).symm.le.trans (Clean.avg_mono_on fun X hx => ?_)
  exact charge_floor hu hg hb ht (fun h => hx (hs X h))
    (charge_allowed hh (by_contra fun h => hx (hψ X h))).1 hi hr hm

lemma dense_volume (hi : NearDense G t r I) (hr : 10 ≤ r) (hu : 0 < U) (hn : ‖ψ‖ = 1) :
    regionVol (d := d) U I ≤ interiorVolume G U t +
      volumeFee G U * avg (d := d) ψ (P G U t) := by
  rw [← Clean.avg_times,← avg_constant hn (interiorVolume G U t),← Clean.avg_plus]
  exact (avg_constant hn _).symm.le.trans (Clean.avg_mono_on fun X _ => full_volume hi hr hu X)

end FromZero.Leaf
