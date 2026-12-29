-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadRule
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
namespace Record
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    (U b c₅ : ℝ) (X : Occupation d L)

def chance (i : Fin (G.k+1)) (x : V d L) (m : Mark) : ℝ :=
  if x ∈ G.centers i then
    if permitted i m then (factor G U b c₅ i x X m)^2 else 0
  else if m = .none then 1 else 0

lemma identity (f g h : ℝ) :
    Real.cos f ^ 2 + (Real.sin f * Real.cos g * Real.sin h)^2 +
      (Real.sin f * Real.sin g)^2 + (Real.sin f * Real.cos g * Real.cos h)^2 = 1 := by
  linear_combination Real.sin_sq_add_cos_sq f +
    Real.sin f ^ 2 * Real.sin_sq_add_cos_sq g +
    Real.sin f ^ 2 * Real.cos g ^ 2 * Real.sin_sq_add_cos_sq h

lemma chance_sum (i : Fin (G.k+1)) (x : V d L) :
    ∑ m, chance G U b c₅ X i x m = 1 := by
  by_cases hx : x ∈ G.centers i
  · have he : (Finset.univ : Finset Mark) =
        {.none,.full,.low,.neither,.thin,.high,.negative} := rfl
    rw [he]
    by_cases hi : i.val = 0
    · have hid := identity (G.angle U b c₅ 0 false (u G U X 0 x))
        (ramp (8*u G U X 0 x/b-1)) (ramp (32*n G X 0 x-1))
      rw [hi] at hx
      rcases lt_or_ge (u G U X 0 x) (3/2) with h|h
      · simp [chance,hi,hx,permitted,fine,factor,h,not_le.mpr h]
        linarith only [hid]
      · simp [chance,hi,hx,permitted,fine,factor,h,not_lt.mpr h]
        linarith only [hid]
    · simp [chance,hx,permitted,hi,factor,Real.cos_sq_add_sin_sq]
  · simp [chance,hx]

abbrev SiteChoices (G : Layout d L) := Fin (G.k+1) → V d L → Mark → ℝ

def totalWeight (f : SiteChoices G) (t : G.Record) := ∏ i, ∏ x, f i x (t i x)

lemma all_choices (f : SiteChoices G) :
    ∑ t : G.Record, totalWeight G f t = ∏ i, ∏ x, ∑ m, f i x m := by
  have inside (i : Fin (G.k+1)) :
      (∏ x, ∑ m, f i x m) = ∑ v : V d L → Mark, ∏ x, f i x (v x) :=
    Fintype.prod_sum (κ := fun _ : V d L => Mark) (f i)
  simp_rw [inside]
  exact (Fintype.prod_sum (κ := fun _ : Fin (G.k+1) => V d L → Mark)
    (fun i v => ∏ x, f i x (v x))).symm

theorem total_one :
    ∑ t : G.Record, totalWeight G (chance G U b c₅ X) t = 1 := by
  rw [all_choices]
  simp [chance_sum]

def fixTag (s : G.Record) (i : Fin (G.k+1)) (x : V d L) (m : Mark) : ℝ :=
  if s i x ≠ .none ∧ s i x ≠ m then 0 else chance G U b c₅ X i x m

lemma fixed_sum {s : G.Record} (hs : Legal G s) (i : Fin (G.k+1)) (x : V d L) :
    ∑ m, fixTag G U b c₅ X s i x m =
      if x ∈ G.centers i then (factor G U b c₅ i x X (s i x))^2 else 1 := by
  by_cases hn : s i x = .none
  · simp [fixTag,hn,chance_sum,factor]
  · obtain ⟨hx,hp⟩ := hs i x hn
    rw [Finset.sum_eq_single (s i x)]
    · simp [fixTag,chance,hx,hp]
    · intro m _ hm
      simp [fixTag,hn,Ne.symm hm]
    · simp

theorem total_fixed {s : G.Record} (hs : Legal G s) :
    ∑ t : G.Record, totalWeight G (fixTag G U b c₅ X s) t = (amp G U b c₅ s X)^2 := by
  rw [all_choices,amp,← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp_rw [fixed_sum G U b c₅ X hs]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.prod_pow]

end Record

end FromZero
