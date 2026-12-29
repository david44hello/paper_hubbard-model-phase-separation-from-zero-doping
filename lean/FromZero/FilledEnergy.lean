-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PortionCut
public import FromZero.CutLinks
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


lemma filled_atom (hu : 0 < U) (hx : x ∈ A) (f : Ensemble d L) (μ : ℝ) :
    polaronR d U ^ 2 * ((filled A f).avg (onSite d U μ x) - rawE d U 0) =
      Join.atom (filled A f) U (background d U) μ 0 x := by
  simp only [Join.atom,onSite,avg_plus,avg_real,avg_sub,filled_double f hx,filled_empty f hx,
    background_scale d hu]
  ring

lemma filled_sum (hu : 0 < U) (Z : Potential d L) (A : SetOfSites d L) (f : Ensemble d L)
    (μ : ℝ) :
    energy Z U μ (filled A f) A =
      (∑ x ∈ A, Join.atom (filled A f) U (background d U) μ 0 x) +
      polaronR d U ^ 2 * (∑ x ∈ A, (filled A f).avg (edges d U x)) +
      polaronR d U ^ 2 * ((∑ x ∈ A, (filled A f).avg (portion Z.short x)) +
        ∑ x ∈ A, (filled A f).avg (portion Z.tail x)) := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← filled_atom hu hx,siteEnergy,starOp,avg_plus,avg_plus,avg_plus]
  ring

lemma portions_price (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (hr : 3 ≤ r) (hL : 2 ≤ L) (A : SetOfSites d L) (f : Ensemble d L) :
    polaronR d U ^ 2 * ((∑ x ∈ A, f.avg (portion Z.short x)) +
        ∑ x ∈ A, f.avg (portion Z.tail x)) ≤
      (∑ S ∈ A.powerset, termPrice Z U f S) +
        faceFactor d C * regionVol (d := d) U (Leaf.strip A r) := by
  have h₁ := portion_cut hz.1 (r := r)
    (fun S h => (hz.2.2.2.2.2.2.1 S).1 (hr.trans_lt h)) hL A f
  have h₂ := portion_cut hz.2.2.2.1 hz.2.2.2.2.2.2.2.1 hL A f
  have h₃ := mul_le_mul_of_nonneg_right (potential_size hz hu hc he)
    (Nat.cast_nonneg (α := ℝ) (Leaf.strip A r).card)
  rw [← strip_units hu]
  simp only [termPrice,← Finset.mul_sum,Finset.sum_add_distrib]
  have h := mul_le_mul_of_nonneg_left
    (show (∑ x ∈ A, f.avg (portion Z.short x)) + (∑ x ∈ A, f.avg (portion Z.tail x)) ≤
      (∑ S ∈ A.powerset, f.avg (Z.short S)) + (∑ S ∈ A.powerset, f.avg (Z.tail S)) +
      faceFactor d C * exchangeJ U * (Leaf.strip A r).card by linarith only [h₁,h₂,h₃])
    (sq_nonneg (polaronR d U))
  exact h.trans_eq (by ring)

lemma filled_box (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (hr : 3 ≤ r) (hL : 2 ≤ L) (A : SetOfSites d L) (f : Ensemble d L) (μ : ℝ) :
    energy Z U μ (filled A f) A ≤ box Z U μ (filled A f) A +
      surfaceRate d C * regionVol (d := d) U (Leaf.strip A r) +
      4 * (d.toNat:ℝ) * polaronR d U ^ 2 * ∑ x ∈ Leaf.strip A (r+1), count f x := by
  have h₁ := edge_cover hu (show 1 ≤ r by omega) hL (filled A f) A
  have h₂ := portions_price hz hu hc he hr hL A (filled A f)
  have h₃ := mul_le_mul_of_nonneg_left (edges_sum (filled A f) A r hu) (sq_nonneg (polaronR d U))
  have h₄ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Leaf.strip A (r+1))
    fun x _ => filled_count A f x) (by positivity : 0 ≤ (d.toNat:ℝ) * polaronR d U ^ 2)
  rw [filled_sum hu,box,surfaceRate,← strip_units hu]
  rw [← strip_units hu] at h₂
  linarith only [h₁,h₂,h₃,h₄]

end FromZero.Patch
