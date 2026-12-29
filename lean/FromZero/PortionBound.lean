-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SiteEnergy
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


lemma portion_bound (F : Family d L) (x : V d L) :
    onorm (d := d) (portion F x) ≤ weight 0 F := by
  have h := weight_at (A := F) (κ := 0) le_rfl x
  simp only [zero_mul,Real.exp_zero,one_mul] at h
  refine le_trans ?_ h
  rw [portion,onorm,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  split
  · rename_i hx
    have hn : (1:ℝ) ≤ S.card := by exact_mod_cast
      (show 1 ≤ S.card from Finset.card_pos.mpr ⟨x,hx⟩)
    rw [map_smul,norm_smul,norm_inv,Complex.norm_natCast]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)
  simp

def faceFactor (d : Dim) (C : ℝ) := (Circuit.shortSupportCap d:ℝ)*C + 1

lemma faceFactor_pos (d : Dim) (hc : 0 < C) : 0 < faceFactor d C := by
  unfold faceFactor
  positivity

lemma potential_size (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1) :
    weight 0 Z.short + weight 0 Z.tail ≤ faceFactor d C * exchangeJ U := by
  obtain ⟨hl,_,_,_,_,_,hs,_,ht⟩ := hz
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have h₁ : weight 0 Z.short ≤
      (Circuit.shortSupportCap d:ℝ) * (C * exchangeJ U) := by
    refine Circuit.short_weight_le (mul_nonneg hc.le hj.le) ?_ (fun S => (hs S).2.1)
    intro S hn
    exact ⟨le_of_not_gt (fun h => hn ((hs S).1 h)),(hl S).1 hn⟩
  have h₂ : weight 0 Z.tail ≤ exchangeJ U := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    simp only [zero_mul,Real.exp_zero,one_mul]
    exact (ht x).trans (mul_le_of_le_one_left hj.le he)
  unfold faceFactor
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add h₁ h₂

def Same (A : SetOfSites d L) (f g : Ensemble d L) :=
  ∀ S ⊆ A, ∀ Q : Op d L, LocalOn S Q → f.avg Q = g.avg Q

def safe (r : ℕ) (x : V d L) (A : SetOfSites d L) :=
  ∀ y : V d L, torusMaxDist x y ≤ r → y ∈ A

lemma portion_same (hl : Local F) (hf : ∀ S, r < S.card → F S = 0)
    (hs : safe r x A) (h : Same A f g) : f.avg (portion F x) = g.avg (portion F x) := by
  apply h A (Finset.Subset.refl _)
  refine LocalOn.finset_sum _ _ fun S _ => ?_
  split
  · rename_i hx
    by_cases hz : F S = 0
    · rw [hz,smul_zero]
      exact .zero
    have hin : Perturbation.Supported (d := d) r S :=
      ⟨le_of_not_gt (fun hr => hz (hf S hr)),(hl S).1 hz⟩
    have hsub : S ⊆ A := by
      intro y hy
      apply hs
      exact Nat.cast_le (α := ℝ) |>.mp
        ((Match.torusMaxDist_le_distance (d := d) x y).trans (Match.local_distance hin hx hy))
    exact .smul _ (.mono hsub (Leaf.local_of_commute (hl S).2.1 (hl S).2.2))
  exact .zero

end FromZero.Patch
