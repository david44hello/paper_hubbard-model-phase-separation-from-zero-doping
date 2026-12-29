-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ZoneGrowth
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

def countFactor (d : Dim) : ℝ := 2*rhoStarConst d + 2*3^d.toNat

theorem sparse_total (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : 1 ≤ G.scale U 0) (hX : amp G U b c t X ≠ 0)
    (ha : allowed (defects (d := d) X)) :
    sparseMass G t X ≤
      countFactor d * (G.scale U 0 ^ d.toNat)^2 * P G U t X +
        2 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c t X := by
  have hn : N G t = (mixed G t ∪ occupied G t) ∪ voids G t := by
    ext y
    unfold N mixed occupied voids
    rw [in_cells,Finset.mem_union,Finset.mem_union,in_cells,in_cells,in_cells]
    simp only [Labels.fine,and_or_left,or_assoc]
  have h (A B : SetOfSites d L) :
      ∑ y ∈ A ∪ B, n G X 0 y ≤ (∑ y ∈ A, n G X 0 y) + ∑ y ∈ B, n G X 0 y := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => n_nonnegative G _ _ _)
  have h₁ := one_le_pow₀ (n := d.toNat) hs
  have h₂ : G.scale U 0 ^ d.toNat ≤ (G.scale U 0 ^ d.toNat)^2 :=
    le_self_pow₀ h₁ (by decide)
  have hρ := Sec1.rhoStarConst_pos d
  have hp : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hρ.le) hp
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (h₁.trans h₂) h₂) (by positivity : 0 ≤ (3:ℝ)^d.toNat)) hp
  unfold sparseMass countFactor
  rw [hn]
  refine (h _ _).trans (add_le_add ((h _ _).trans (add_le_add
    (mixed_bound G hu t X) (occupied_bound G hu hb hX))) (void_smooth G hu hX ha) |>.trans ?_)
  linarith only [h₃,h₄]

end FromZero.Contours
