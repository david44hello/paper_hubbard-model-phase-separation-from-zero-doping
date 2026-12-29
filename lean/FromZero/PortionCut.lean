-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RegionalJoin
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


def beyond (F : Family d L) (A : SetOfSites d L) : Family d L :=
  fun S => if S ⊆ A then 0 else F S

lemma beyond_weight (F : Family d L) (A : SetOfSites d L) :
    weight 0 (beyond F A) ≤ weight 0 F := by
  refine Finset.sup'_le _ _ fun x _ => le_trans ?_ (weight_at (A := F) (κ := 0) le_rfl x)
  refine Finset.sum_le_sum fun S _ => ?_
  simp only [zero_mul,Real.exp_zero,one_mul,beyond]
  split_ifs <;> simp [onorm]

lemma beyond_off (hl : Local F) (hf : ∀ S, r < S.card → F S = 0)
    (hs : safe r x A) : portion (beyond F A) x = 0 := by
  refine Finset.sum_eq_zero fun S _ => ?_
  split
  · rename_i hx
    have he : beyond F A S = 0 := by
      by_cases hz : F S = 0
      · simp [beyond,hz]
      have hin : Perturbation.Supported (d := d) r S :=
        ⟨le_of_not_gt (fun hr => hz (hf S hr)),(hl S).1 hz⟩
      exact ite_eq_left (fun y hy => hs y (Nat.cast_le (α := ℝ) |>.mp
        ((Match.torusMaxDist_le_distance (d := d) x y).trans (Match.local_distance hin hx hy))))
    rw [he,smul_zero]
  rfl

lemma portion_split (hl : Local F) (A : SetOfSites d L) :
    (∑ x ∈ A, portion F x) = (∑ S ∈ A.powerset, F S) + ∑ x ∈ A, portion (beyond F A) x := by
  have he : A.powerset = Finset.univ.filter (fun S => S ⊆ A) := by ext; simp
  rw [he,Finset.sum_filter]
  unfold portion
  rw [Finset.sum_comm,Finset.sum_comm (s := A),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hs : S ⊆ A
  · simp only [beyond,hs,ite_true,smul_zero,ite_self,Finset.sum_const_zero,add_zero]
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hs,Finset.sum_const]
    by_cases he : S = ∅
    · simp [he,hl.zero]
    have hc : (S.card:ℂ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_inv_smul₀ hc]
  simp [beyond,hs]

theorem portion_cut (hl : Local F) (hf : ∀ S, r < S.card → F S = 0)
    (hL : 2 ≤ L) (A : SetOfSites d L) (f : Ensemble d L) :
    (∑ x ∈ A, f.avg (portion F x)) ≤
      (∑ S ∈ A.powerset, f.avg (F S)) + weight 0 F * (Leaf.strip A r).card := by
  rw [← avg_sum,portion_split hl,avg_plus,avg_sum,avg_sum]
  refine add_le_add le_rfl ?_
  have h (x : V d L) (hx : x ∈ A) : f.avg (portion (beyond F A) x) ≤
      if x ∈ Leaf.strip A r then weight 0 F else 0 := by
    split
    · exact (le_abs_self _).trans ((portion_abs f _ _).trans (beyond_weight F A))
    rename_i hn
    rw [beyond_off hl hf (outside_strip hL hx hn),avg_zero]
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_ite_mem,Finset.sum_const,nsmul_eq_mul,mul_comm] at hh
  have hnn : 0 ≤ weight 0 F := (onorm_nonneg _).trans (portion_bound F 0)
  exact hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Finset.card_le_card Finset.inter_subset_right)) hnn)

end FromZero.Patch
