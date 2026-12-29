-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalRemoval
public import FromZero.RemovalBounds
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Clean
variable {d : Dim} {L r : ℕ} [NeZero L] {U : ℝ} {s : Match.Seeds (V d L)}

/-- Each endpoint of an ordered nearest-neighbor pair contributes
at most the degree bound times the total site cost. -/
lemma adjacent_endpoint_sum_le (f : V d L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
      f x + f y else 0) ≤ 4 * (d.toNat : ℝ) * ∑ x, f x := by
  let w (x y : V d L) := if (torusGraph d.toNat L).Adj x y then f x else 0
  have hsum : (∑ x, ∑ y, w x y) ≤ 2 * (d.toNat : ℝ) * ∑ x, f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold w
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hf x)
    exact_mod_cast torus_degLe d.toNat L x
  have hsplit (x y : V d L) :
      (if (torusGraph d.toNat L).Adj x y then f x + f y else 0) =
        w x y + w y x := by
    by_cases ha : (torusGraph d.toNat L).Adj x y
    · simp only [w,ha,ha.symm,ite_true]
    · have hyx : ¬ (torusGraph d.toNat L).Adj y x := fun h => ha h.symm
      simp only [w,ha,hyx,ite_false,add_zero]
  simp only [hsplit,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => w y x)]
  exact (add_le_add hsum hsum).trans_eq (by ring)

/-- The bond contribution to the removal energy in Proposition 4.1.
The factor one half accounts for the two orientations of each bond.
The estimate uses only the degree upper bound and the local loss
bound on the connected support of each adjacent pair. -/
theorem bond_shift (hs : s.bounded) (hu : 4 ≤ U) (hr : 3 ≤ r) (ψ : Vec d L)
    (f : V d L → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q →
      avg (d := d) ψ (fun X => rowLoss (d := d) s Q true X + 2 * hitCost (d := d) s Q X) ≤
        ∑ x ∈ Q, f x) :
    shift (d := d) s ψ (((1:ℂ)/2) •
      ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
        bond (d := d) U x y else 0) ≤ 34 * (d.toNat:ℝ) * ∑ x, f x := by
  have hbond (x y : V d L) (ha : (torusGraph d.toNat L).Adj x y) :
      shift (d := d) s ψ (bond (d := d) U x y) ≤ 17 * (f x + f y) := by
    have hQ : Perturbation.Supported (d := d) r ({x,y} : SetOfSites d L) := by
      refine ⟨?_,?_⟩
      · rw [Finset.card_pair ha.ne]
        omega
      · rw [Finset.coe_insert,Finset.coe_singleton]
        exact SimpleGraph.induce_pair_connected_of_adj ha
    have hc := hb {x,y} hQ
    rw [Finset.sum_pair ha.ne] at hc
    have hl := shift_local (d := d) (q := true) hs
      (bond_outside (d := d) U x y) (bond_electrons (d := d) U x y)
      (fun _ => bond_doublons (d := d) U x y) ψ
    refine hl.trans ((mul_le_mul_of_nonneg_left hc (onorm_nonneg (d := d) _)).trans ?_)
    exact mul_le_mul_of_nonneg_right (bond_norm (d := d) hu x y)
      (add_nonneg (hf x) (hf y))
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hhalf,shift_scale,shift_sum]
  calc
    _ ≤ (1/2 : ℝ) * (17 * ∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then f x + f y else 0) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_filter,← Finset.sum_filter,shift_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => hbond x y (Finset.mem_filter.mp hy).2
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (adjacent_endpoint_sum_le (d := d) f hf)
        (by norm_num : (0 : ℝ) ≤ 1/2 * 17)).trans_eq (by ring)

end Clean

end FromZero
