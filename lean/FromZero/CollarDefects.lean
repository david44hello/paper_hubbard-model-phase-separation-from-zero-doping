-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BandMass
public import FromZero.PairedCount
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


open Clean HubbardCoexistence.Phys
variable {h : ℕ} {ψ : Vec d L}

lemma collar_defects (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0) (ha : allowed (defects (d := d) X)) :
    defectCount (collar G t) X ≤
      bandCost d G.M (G.scale U 0) * P G U t X + 4 * selected (collar G t) X +
        2 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c t X := by
  have h := local_defect (I := collar G t) ha
  unfold defectCount
  linarith only [h,band_mass hu hg hb ht hX ha]

theorem collar_defect_avg (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hs : Supported G U b c t ψ) :
    expect (localVacancies (d := d) (collar G t) + localDoublons (collar G t)) ψ ≤
      bandCost d G.M (G.scale U 0) * avg (d := d) ψ (P G U t) +
      4 * avg (d := d) ψ (selected (collar G t)) +
      2 * G.scale U 0 ^ (d.toNat+2) * avg (d := d) ψ (Jcost G U b c t) := by
  rw [defect_expect,← avg_times,← avg_times,← avg_times,← avg_plus,← avg_plus]
  refine avg_mono_on fun X hx => collar_defects hu hg hb ht (fun h => hx (hs X h)) ?_
  exact (charge_allowed hh (by_contra fun h => hx (hψ X h))).1

lemma band_nn (d : Dim) (M : ℕ) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ bandCost d M S := by
  have h := Sec1.rhoStarConst_pos d
  unfold bandCost Contours.countFactor
  positivity

lemma band_mono (d : Dim) (M : ℕ) {S T : ℝ} (hS : 0 ≤ S) (h : S ≤ T) :
    bandCost d M S ≤ bandCost d M T := by
  have hρ := Sec1.rhoStarConst_pos d
  have ht := hS.trans h
  unfold bandCost Contours.countFactor
  gcongr

end FromZero.Leaf
