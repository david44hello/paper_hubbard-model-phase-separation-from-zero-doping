-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StripShift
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
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

variable {A : SetOfSites d L}

lemma selected_mono (X : Occupation d L) (h : I ⊆ A)
    (ha : allowed (defects (d := d) X)) : selected I X ≤ selected A X := by
  refine mean_mono _ _ (bare_weight_nonnegative _)
    (positive_law (d := d) (bare_bounded d L) ha false) fun π => ?_
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hn : I.Nonempty
  · obtain ⟨z,hz,he⟩ := nearest hn p.1
    have hle := (separation_le (h hz) p.1).trans_eq he.symm
    have hne := hn.mono h
    have hd := distance_nonneg (d := d) p.1 p.2
    have h₀ := separation_nn A p.1
    simp only [surfaceSeeds,hn,hne,ite_true,pairCut]
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (pow_le_pow_left₀
      (div_nonneg (by positivity) (add_nonneg zero_le_one (separation_nn I p.1)))
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add le_rfl hle)) _)) (by norm_num)
  simp only [surfaceSeeds,ite_eq_right hn]
  split
  · exact ((pairCut_bounded (d := d) (L := L) (separation_nn A p.1)).2 p.1 p.2).1
  exact le_rfl

def defectCount (I : SetOfSites d L) (X : Occupation d L) : ℝ :=
  (emptySites X ∩ I).card + ((doublons (d := d) X ∩ I).card:ℝ)

lemma defect_apply (I : SetOfSites d L) (ψ : Vec d L) (X : Occupation d L) :
    (localVacancies (d := d) I + localDoublons I) ψ X =
      (defectCount I X : ℂ) * ψ X := by
  rw [LinearMap.add_apply,PiLp.add_apply,localVacancies_apply,localDoublons_apply,
    Finset.inter_comm I,Finset.inter_comm I,← add_mul,defectCount,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  rfl

lemma defect_expect (I : SetOfSites d L) (ψ : Vec d L) :
    expect (localVacancies (d := d) I + localDoublons I) ψ =
      avg (d := d) ψ (defectCount I) := by
  rw [Pin.expect_diag (defect_apply I ψ)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma defect_on_void (hu : 0 < U) (hX : amp G U b c t X ≠ 0)
    (ha : allowed (defects (d := d) X)) (hI : I ⊆ voidSites G t ∩ collar G t) :
    defectCount I X ≤ 4 * selected (collar G t) X +
      2 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c t X := by
  have hx := local_defect (I := I) ha
  have hp := selected_mono X (hI.trans Finset.inter_subset_right) ha
  have h := (Finset.sum_le_sum_of_subset_of_nonneg (hI.trans Finset.inter_subset_left)
    (fun _ _ _ => realProb_nonneg (X := X) _)).trans (void_total G hu hX ha)
  unfold defectCount
  linarith only [hx,hp,h]

theorem defect_avg (hu : 0 < U) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hs : Supported G U b c t ψ) (hI : I ⊆ voidSites G t ∩ collar G t) :
    expect (localVacancies (d := d) I + localDoublons I) ψ ≤
      4 * avg (d := d) ψ (selected (collar G t)) +
      2 * G.scale U 0 ^ (d.toNat+2) * avg (d := d) ψ (Jcost G U b c t) := by
  rw [defect_expect,← avg_times,← avg_times,← avg_plus]
  refine avg_mono_on fun X hx => defect_on_void hu (fun h => hx (hs X h)) ?_ hI
  exact (charge_allowed hh (by_contra fun h => hx (hψ X h))).1

end FromZero.Leaf
