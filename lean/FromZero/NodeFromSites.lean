-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.OscSite
public import FromZero.OscTotal
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match

lemma node_nonneg (Z : Potential d L) (U : ℝ) (β : Occupation d L → ℝ)
    (X : Occupation d L) : 0 ≤ nodePrice Z U β X := by
  refine mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by norm_num) ?_)
    (mul_nonneg (by norm_num) ?_))
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split
    · exact sq_nonneg _
    exact le_rfl
  exact Finset.sum_nonneg fun _ _ => add_nonneg
    (mul_nonneg (onorm_nonneg (d := d) _) (sq_nonneg _))
    (mul_nonneg (onorm_nonneg (d := d) _) (sq_nonneg _))

theorem node_from_sites {β : Occupation d L → ℝ} {a e : V d L → ℝ}
    (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hz : Z.good U C₀ ε r) (ha : ∀ y, 0 ≤ a y) (he : ∀ y, 0 ≤ e y)
    (h : coversAngle (d := d) r β X a e)
    (hn : ∀ V W, defects (d := d) V = defects (d := d) W → β V = β W) :
    nodePrice Z U β X ≤
      8 * (polaronR d U ^ 2 * (totalCost d C₀ * (∑ y, a y) +
        ε * exchangeJ U * (∑ y, e y))) := by
  have h₁ := hop_sites hr ha h
  have h₂ := osc_total hu hr hc hε hz ha he (fun _ hQ => osc_sites ha he h hn hQ)
  unfold nodePrice
  rw [mul_left_comm 8]
  refine mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans ?_) (sq_nonneg _)
  have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) d.toNat)
    (Finset.sum_nonneg (s := Finset.univ) (fun y _ => ha y))
  unfold totalCost
  linarith only [h₃]

theorem node_flat {β : Occupation d L → ℝ}
    (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hz : Z.good U C₀ ε r)
    (h : coversAngle (d := d) r β X (fun _ => 0) (fun _ => 0))
    (hn : ∀ V W, defects (d := d) V = defects (d := d) W → β V = β W) :
    nodePrice Z U β X = 0 := by
  apply le_antisymm _ (node_nonneg _ _ _ _)
  simpa using node_from_sites hu hr hc hε hz (fun _ => le_rfl) (fun _ => le_rfl) h hn

end FromZero.Record
