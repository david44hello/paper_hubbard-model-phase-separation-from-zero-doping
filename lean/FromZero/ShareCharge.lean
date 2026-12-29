-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiniteShare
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

open Spin Coherent
variable {D₀ : Setup} {m p b η : ℝ} {s : V d L}

lemma term_moment (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C)
    (he : ε ≤ 1) (f : Ensemble d L) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then |termPrice Z U f S| else 0) ≤
    faceFactor d C / polaronR d U ^ d.toNat := by
  have h := potential_size hz hu hc he
  have hw (F : Family d L) :
      (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (F S) else 0) ≤ weight 0 F := by
    simpa only [zero_mul,Real.exp_zero,one_mul] using weight_at (A := F) (κ := 0) le_rfl x
  have hb := mul_le_mul_of_nonneg_left ((add_le_add (hw Z.short) (hw Z.tail)).trans h)
    (sq_nonneg (polaronR d U))
  rw [← Join.scaled_volume d hu]
  refine le_trans ?_ (hb.trans_eq (by ring))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rw [termPrice,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (avg_abs _ _) (avg_abs _ _))) (sq_nonneg _)
  simp

lemma share_abs (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C)
    (he : ε ≤ 1) (f : Ensemble d L) (x : V d L) :
    |share (termPrice Z U f) x| ≤ faceFactor d C / polaronR d U ^ d.toNat := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (term_moment hz hu hc he f x))
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rename_i hx
    rw [abs_div,Nat.abs_cast]
    exact div_le_self (abs_nonneg _)
      (by exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr ⟨x,hx⟩))
  exact (abs_zero).le

lemma share_cross (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C)
    (he : ε ≤ 1) (f : Ensemble d L) (A : SetOfSites d L) :
    (∑ S ∈ A.powerset, termPrice Z U f S) - (∑ x ∈ A, share (termPrice Z U f) x) ≤
      faceFactor d C / polaronR d U ^ d.toNat * (Join.border (d := d) A).card := by
  have h := touch_sum (Join.border (d := d) A) (fun S => |termPrice Z U f S|)
    _ (fun _ => abs_nonneg _) (fun x _ => term_moment hz hu hc he f x)
  refine (le_abs_self _).trans ((Join.share_error _ _ (empty_term hz f)).trans (le_trans ?_ h))
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : crossing A S
  · rw [ite_eq_left hS]
    split
    · rename_i hd
      have hzero (F : Family d L) (hl : Local F) : F S = 0 := by
        by_contra hn
        obtain ⟨x,hx,hxa⟩ := Finset.not_disjoint_iff.mp hS.1
        obtain ⟨y,hy,hya⟩ := Finset.not_subset.mp hS.2
        obtain ⟨p,_⟩ := ((hl S).1 hn).exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
        exact Join.exits (d := d) p hxa hya hd
      rw [termPrice,hzero _ hz.1,hzero _ hz.2.2.2.1,avg_zero,add_zero,mul_zero,abs_zero]
    exact le_rfl
  rw [ite_eq_right hS]
  split
  · exact le_rfl
  exact abs_nonneg _

end FromZero.Patch
