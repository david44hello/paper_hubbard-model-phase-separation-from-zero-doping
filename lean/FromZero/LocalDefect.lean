-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GainChoice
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

lemma pair_site (I : SetOfSites d L) (x y : V d L) :
    (if x ∈ I then (1:ℝ) else 0) + (if y ∈ I then (1:ℝ) else 0) ≤
      4 * (surfaceSeeds I (fun _ => 0)).pair x y := by
  by_cases hx : x ∈ I
  · have hv := (zero_separation hx).le.trans (distance_nonneg (d := d) x y)
    rw [near_selected ⟨x,hx⟩ x y hv,ite_eq_left hx]
    split <;> norm_num
  by_cases hy : y ∈ I
  · rw [near_selected ⟨y,hy⟩ x y (separation_le hy x),ite_eq_right hx,ite_eq_left hy]
    norm_num
  rw [ite_eq_right hx,ite_eq_right hy,add_zero]
  refine mul_nonneg (by norm_num) ?_
  dsimp only [surfaceSeeds]
  split
  · exact ((pairCut_bounded (d := d) (L := L) (separation_nn I x)).2 x y).1
  exact le_rfl

lemma raw_defect {π : Pairs (V d L)} (hv : Valid (defects (d := d) X) π)
    (I : SetOfSites d L) :
    ((emptySites X ∩ I).card:ℝ) + ((doublons (d := d) X ∩ I).card:ℝ) ≤
      (∑ z ∈ marks (defects (d := d) X) π, if z ∈ I then (1:ℝ) else 0) +
        4 * ∑ p ∈ π, (surfaceSeeds I (fun _ => 0)).pair p.1 p.2 := by
  let g := fun z : V d L => if z ∈ I then (1:ℝ) else 0
  have hh := decomposed hv g
  have he : ∑ y ∈ doubles (defects (d := d) X), g y = ∑ p ∈ π, g p.2 := by
    rw [← hv.1]
    exact Finset.sum_image (fun _ ha _ hb h => hv.2.2.1 ha hb h)
  have hp := Finset.sum_le_sum (s := π) fun p _ => pair_site I p.1 p.2
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hp
  rw [Finset.sum_sub_distrib,extract_holes,extract_doubles] at hh
  rw [extract_doubles] at he
  have hcount (A : SetOfSites d L) : ∑ z ∈ A, g z = ((A ∩ I).card:ℝ) := by
    rw [show g = (fun z => if z ∈ I then (1:ℝ) else 0) from rfl,Finset.sum_ite_mem]
    simp
  rw [hcount (emptySites X),hcount (doublons (d := d) X)] at hh
  rw [hcount] at he
  unfold g at hh he
  linarith only [hh,he,hp]

theorem local_defect {I : SetOfSites d L} (ha : allowed (defects (d := d) X)) :
    (((emptySites X ∩ I).card:ℝ) - (∑ z ∈ I, realProb d X z)) +
       ((doublons (d := d) X ∩ I).card:ℝ) ≤ 4 * selected I X := by
  let D := defects (d := d) X
  let W := bare (d := d) (L := L)
  let g := fun z : V d L => if z ∈ I then (1:ℝ) else 0
  have he : count W D g = ∑ z ∈ I, realProb d X z := by simp [count,g,W,D,realProb]
  have hz := positive_law (d := d) (bare_bounded d L) ha false
  have h : ((emptySites X ∩ I).card:ℝ) + ((doublons (d := d) X ∩ I).card:ℝ) ≤
      count W D g + 4 * selected I X := by
    rw [count_eq_mean,selected,← mean_mul]
    change _ ≤ mean W D false _ + mean W D false _
    rw [← mean_add]
    refine (mean_const W hz _).symm.le.trans ?_
    exact mean_mono_valid W (kernel_w _) (bare_bounded d L) ha false fun π hπ => raw_defect hπ I
  rw [he] at h
  linarith only [h]

end FromZero.Leaf
