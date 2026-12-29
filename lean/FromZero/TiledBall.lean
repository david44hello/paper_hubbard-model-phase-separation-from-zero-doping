-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ShellMass
public import FromZero.SurfaceProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

/-- A ball of base corners in the periodic maximum distance is a grid box
without self-overlap. Its side is `2*r+1` until it covers the whole grid. -/
theorem tiled_ball {r : ℕ} (hx : x ∈ G.centers 0) :
    ∃ m ≤ 2*r+1, ∃ a ∈ G.centers 0, m*G.q ≤ L ∧
      ((G.centers 0).filter fun z => torusMaxDist z x ≤ r*G.q) =
        gridBox d L G.q m a := by
  rw [base_corners] at hx ⊢
  have hL : L / G.q * G.q = L := Nat.div_mul_cancel G.grid.divides
  by_cases hfit : 2*r+1 ≤ L / G.q
  · -- Translate the signed offsets to the half-open integer box.
    let v : Fin d.toNat → ℤ := fun _ => -(r:ℤ)
    have hmL : (2*r+1)*G.q ≤ L :=
      (Nat.mul_le_mul_right G.q hfit).trans_eq hL
    refine ⟨2*r+1,le_rfl,stepBy G.q x v,step_corner G.grid.divides hx v,hmL,?_⟩
    ext z
    rw [Finset.mem_filter,gridBox,Finset.mem_image]
    constructor
    · rintro ⟨hz,hd⟩
      obtain ⟨k,hk,rfl⟩ := near_offset (r := r) G.grid.positive G.grid.divides hz hx hd
      refine ⟨k-v,mem_latBox_zero.mpr ?_,?_⟩
      · intro j
        have := hk j
        simp only [Pi.sub_apply,v]
        omega
      · rw [← stepBy_add,add_sub_cancel]
    · rintro ⟨w,hw,rfl⟩
      rw [← stepBy_add]
      have hshift (j) : -(r:ℤ) ≤ (v+w) j ∧ (v+w) j ≤ r := by
        have := mem_latBox_zero.mp hw j
        simp only [Pi.add_apply,v]
        omega
      exact ⟨step_corner G.grid.divides hx (v+w),
        step_distance (q := G.q) (r := r) x hshift⟩
  · -- Every coordinate is within half the period of the center.
    have hm : L / G.q ≤ 2*r := by omega
    have hdiam : L ≤ 2*(r*G.q) := by
      rw [← mul_assoc]
      exact hL.symm.le.trans (Nat.mul_le_mul_right G.q hm)
    have hzero : (0 : V d L) ∈ corners d L G.q := by
      rw [corners,Finset.mem_filter]
      refine ⟨Finset.mem_univ _,fun j => ?_⟩
      change G.q ∣ (0 : ZMod L).val
      rw [ZMod.val_zero]
      exact dvd_zero G.q
    refine ⟨L / G.q,by omega,0,hzero,hL.le,?_⟩
    have hall : ((corners d L G.q).filter fun z => torusMaxDist z x ≤ r*G.q) =
        corners d L G.q := by
      apply Finset.filter_eq_self.mpr
      intro z _
      unfold torusMaxDist
      apply Finset.sup_le
      intro j _
      have hv : (z j - x j).val < L := ZMod.val_lt _
      omega
    rw [hall]
    symm
    apply Finset.eq_of_subset_of_card_le (gridBox_subset_corners G.grid.divides hzero)
    rw [card_block_corners G.grid.divides,card_gridBox G.grid.positive hL.le 0]

end FromZero.Contours
