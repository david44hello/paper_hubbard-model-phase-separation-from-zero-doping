-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafDebits
public import FromZero.VoidBoundary
public import FromZero.EstimateTail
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
variable {A B F : ℝ}

/-- The fine threshold count in Proposition 5.3. Mixed and occupied cells
are charged by cardinality, and void cells by their smoothed count. -/
theorem fine_count (hu : 0 < U) (hs : 1 ≤ G.scale U 0) {t : G.Record}
    (hx : amp G U b c t X ≠ 0) (ha : allowed (defects (d := d) X)) :
    (∑ y ∈ N G t, Match.ind (1/40 ≤ n G X 0 y)) ≤
      (2 + 80*3^d.toNat) * G.scale U 0 ^ d.toNat * Labels.P G U t X +
        80 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c t X := by
  let T := mixed G t ∪ occupied G t
  let f (y : V d L) := Match.ind (1/40 ≤ n G X 0 y)
  have hN : N G t = T ∪ voids G t := by
    ext y
    unfold N T mixed occupied voids
    rw [in_cells,Finset.mem_union,Finset.mem_union,in_cells,in_cells,in_cells]
    simp only [Labels.fine,and_or_left,or_assoc]
  have hsplit : (∑ y ∈ N G t, f y) ≤
      (∑ y ∈ T, f y) + ∑ y ∈ voids G t, f y := by
    rw [hN,← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ =>
      Match.ind_nonnegative (1/40 ≤ n G X 0 y))
  have hT : (∑ y ∈ T, f y) ≤
      (1 + G.scale U 0 ^ d.toNat) * Labels.P G U t X := by
    have h₁ : (∑ y ∈ T, f y) ≤ ∑ _y ∈ T, (1:ℝ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      unfold f Match.ind
      split <;> simp
    rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h₁
    have hcard : (T.card:ℝ) ≤
        ((mixed G t).card:ℝ) + ((occupied G t).card:ℝ) := by
      unfold T
      exact_mod_cast Finset.card_union_le (mixed G t) (occupied G t)
    have hm : ((mixed G t).card:ℝ) ≤ Labels.P G U t X := by
      have hsub : mixed G t ⊆ border G t := by
        unfold border
        exact Finset.subset_union_left
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (border_card G hu t X)
    have ho := (div_le_iff₀ (pow_pos (unit_volume_pos G hu 0) d.toNat)).mp
      (price_components G hu t X).2
    refine (h₁.trans (hcard.trans (add_le_add hm ho))).trans_eq ?_
    ring
  have hv : (∑ y ∈ voids G t, f y) ≤ 40 * ∑ y ∈ voids G t, n G X 0 y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold f Match.ind
    split
    · rename_i hy
      linarith only [hy]
    · exact mul_nonneg (by norm_num) (n_nonnegative G X 0 y)
  have hp : 0 ≤ Labels.P G U t X := pay_nonnegative G hu t X _
  have h₂ : 1 + G.scale U 0 ^ d.toNat ≤ 2 * G.scale U 0 ^ d.toNat := by
    rw [_root_.two_mul]
    exact add_le_add (one_le_pow₀ hs) le_rfl
  have hnear := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 3^d.toNat)) hp
  have hvoid := (void_smooth G hu hx ha).trans (add_le_add le_rfl hnear)
  refine hsplit.trans ?_
  refine (add_le_add (hT.trans (mul_le_mul_of_nonneg_right h₂ hp))
    (hv.trans (mul_le_mul_of_nonneg_left hvoid (by norm_num : (0:ℝ) ≤ 40)))).trans_eq ?_
  ring

end FromZero.Record
