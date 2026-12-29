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

open WeakExchange.Absorb Whitney HubbardCoexistence.Phys
variable {I : SetOfSites d L} {r m : ℕ} {y : V d L}

open CellSurface

/-- Sum the probability that a site lies in the translated strip
only over the contour neighborhood. Every strip has the same size. -/
lemma strip_area (t : G.Record) (hM : 20 ≤ G.M) (hr : r ≤ G.q) :
    ((strip (voidCore G t) r).card : ℝ) ≤
      ((collar G t).card:ℝ) * (3 * (d.toNat:ℝ) * ((r:ℝ)+1) / G.q) := by
  let F := fun x : V d L => fun A : SetOfSites d L =>
    if x ∈ strip A r then (1:ℝ) else 0
  have hw := uniformShiftWeights_valid d.toNat G.grid.positive
  have hp (x : V d L) :
      (Low.regionLaw hw (voidCore G t)).mean (F x) ≤
        3 * (d.toNat:ℝ) * ((r:ℝ)+1) / G.q := by
    have h := Low.prob_near_boundary_le G.grid.positive G.grid.divides hw (void_grid G t) r x
    rw [mul_one] at h
    refine le_trans (Law.mean_le _ ?_) h
    intro A _
    unfold F strip
    split_ifs <;> exact le_rfl
  have h := Finset.sum_le_sum (s := collar G t) (fun x _ => hp x)
  rw [← Law.mean_sum,Low.regionLaw_mean,Finset.sum_const,nsmul_eq_mul] at h
  have he (u : Draw d G.q) : ∑ x ∈ collar G t, F x (Low.translated (voidCore G t) u) =
      ((strip (voidCore G t) r).card:ℝ) := by
    have hsub : strip (Low.translated (voidCore G t) u) r ⊆ collar G t :=
      (void_strip hM hr u t).trans Finset.inter_subset_right
    unfold F
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hsub,Finset.sum_const,
      nsmul_eq_mul,mul_one,Low.translated,strip_card]
  simpa only [he,Law.mean_const] using h

def areaScale (d : Dim) (r : ℕ) :=
  3 * (d.toNat:ℝ) * ((r:ℝ)+1)

lemma strip_average {ψ : Vec d L} (t : G.Record) (hM : 20 ≤ G.M) (hr : r ≤ G.q)
    (hu : 0 < U) (hs : 1 ≤ G.scale U 0) (hn : ‖ψ‖ = 1) :
    regionVol (d := d) U (strip (voidCore G t) r) ≤
      areaScale d r * collarFactor d G.M (G.scale U 0) / G.q *
        avg (d := d) ψ (P G U t) := by
  have hp := HubbardSurface.polaronR_pos d hu
  have hq : (0:ℝ) < G.q := Nat.cast_pos.mpr G.grid.positive
  have h := (strip_area t hM hr).trans
    (mul_le_mul_of_nonneg_right (collar_average hu hs t hn) (by positivity))
  refine (div_le_div_of_nonneg_right h (pow_pos hp d.toNat).le).trans_eq ?_
  unfold areaScale
  field_simp

end FromZero.Leaf
