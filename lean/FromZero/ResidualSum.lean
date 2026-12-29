-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.OffsetSum
public import ExactHubbard.ShiftBoundary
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


open CellSurface

lemma offset_small (s x : V d L) : torusMaxDist x (x + offset d s) ≤ 4 := by
  have he : torusMaxDist x (x + offset d s) = torusMaxDist (offset d s) 0 := by
    rw [Whitney.torusMaxDist_comm,← Whitney.torusMaxDist_sub_right _ _ x]
    simp
  rw [he,Whitney.torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun i _ => ?_
  unfold Whitney.coordDist
  simp only [Pi.zero_apply,sub_zero,offset]
  exact (min_le_left _ _).trans ((ZMod.val_natCast L _).le.trans
    ((Nat.mod_le _ _).trans (Nat.mod_lt _ (by decide : 0 < 4)).le))

lemma offset_diff (hL : 2 ≤ L) (A : SetOfSites d L) (s : V d L) (w : V d L → ℝ) :
    ∑ x ∈ A, w (s - offset d s + x) ≤ (∑ x ∈ A, w (s+x)) +
      ∑ x ∈ Leaf.strip A 4, |w (s+x)| := by
  have he : (∑ x ∈ A, w (s - offset d s + x)) =
      ∑ x ∈ shiftRegion A (-offset d s), w (s+x) := by
    rw [translate_sum]
    exact Finset.sum_congr rfl fun x _ => congrArg w (by abel)
  have hsum (B : SetOfSites d L) (v : V d L → ℝ) :
      ∑ x ∈ B, v x = ∑ x, if x ∈ B then v x else 0 := by simp
  rw [he,hsum,hsum A,hsum (Leaf.strip A 4),← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [mem_shiftRegion,sub_neg_eq_add]
  by_cases hx : x ∈ Leaf.strip A 4
  · rw [ite_eq_left hx]
    split_ifs <;> linarith [abs_nonneg (w (s+x)),le_abs_self (w (s+x)),neg_le_abs (w (s+x))]
  have hiff : x + offset d s ∈ A ↔ x ∈ A := by
    refine ⟨fun h => Classical.byContradiction fun h' => ?_,fun h => outside_strip hL h hx _ (offset_small s x)⟩
    have ht : x ∉ Leaf.strip Aᶜ 4 := by rwa [strip_compl]
    exact Finset.mem_compl.mp (outside_strip hL (Finset.mem_compl.mpr h') ht _ (offset_small s x)) h
  simp [hiff,hx]

theorem residual_sum (hL : 2 ≤ L) (A : SetOfSites d L) (w : V d L → ℝ) :
    (∑ s : V d L, ∑ x ∈ A, w (s - offset d s + x)) ≤
      A.card * (∑ x, w x) + ((Leaf.strip A 4).card:ℝ) * ∑ x, |w x| := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => offset_diff hL A s w
  simpa only [Finset.sum_add_distrib,all_shifts A w,
    all_shifts (Leaf.strip A 4) (fun x => |w x|)] using h

lemma strip_four_card (A : SetOfSites d L) :
    (Leaf.strip A 4).card ≤ 2 * (boundary d L A).card * 9^d.toNat := by
  have hs : Leaf.strip A 4 ⊆ (Join.border (d := d) A).biUnion (neighborhood d 1 4) := by
    have hcorner (v : V d L) : v ∈ corners d L 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => one_dvd _⟩
    intro x hx
    obtain ⟨y,hy,hd⟩ := (Join.mem_zone (d := d) (m := 4) A x).mp hx
    obtain ⟨k,hk,he⟩ := near_offset (d := d) (q := 1) (r := 4)
      zero_lt_one (one_dvd L) (hcorner x) (hcorner y) (by simpa [near] using hd)
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image.mpr
      ⟨k,Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hk i)),he.symm⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (fun x _ => neighborhood_card (d := d) (q := 1) (r := 4) x)).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Coherent.border_card A)

end FromZero.Patch
