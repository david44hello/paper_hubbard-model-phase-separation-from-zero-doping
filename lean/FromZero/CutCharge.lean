-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Crossing
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

variable {A : SetOfSites d L}

lemma cuts_compl (h : cuts A I) : cuts A Iᶜ := by
  intro u v huv
  rcases h u v huv with he|he
  · exact .inl (by simp only [Finset.mem_compl,he])
  exact .inr he

lemma cut_pay (h : cuts A I) (x y : V d L) :
    |(if x ∈ I then (1:ℝ) else 0) - (if y ∈ I then (1:ℝ) else 0)| ≤
      crossFactor d * (surfaceSeeds A (fun _ => 0)).pair x y := by
  have hp : 0 ≤ (surfaceSeeds A (fun _ => 0)).pair x y := by
    dsimp only [surfaceSeeds]
    split
    · exact ((pairCut_bounded (d := d) (L := L) (separation_nn A x)).2 x y).1
    exact le_rfl
  have h₁ := mul_nonneg (crossFactor_pos d).le hp
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
  · simp only [hx,hy,ite_true,sub_self,abs_zero]; exact h₁
  · simpa [hx,hy] using pair_crosses h hx hy
  · simpa [hx,hy] using pair_crosses (cuts_compl h)
      (Finset.mem_compl.mpr hx) (fun he => (Finset.mem_compl.mp he) hy)
  simp only [hx,hy,ite_false,sub_self,abs_zero]
  exact h₁

theorem cut_charge (h : cuts A I) (ha : allowed (defects (d := d) X)) :
    |missing (d := d) I X - ∑ z ∈ I, realProb d X z| ≤ crossFactor d * selected A X := by
  let f := fun z : V d L => if z ∈ I then (1:ℝ) else 0
  have he : count (bare (d := d)) (defects (d := d) X) f = ∑ z ∈ I, realProb d X z := by
    simp [count,f,realProb]
  rw [sharp_signed,← he]
  refine (signed_error ha f).trans ?_
  unfold selected
  rw [← mean_mul]
  refine mean_mono _ _ (bare_weight_nonnegative _)
    (positive_law (d := d) (bare_bounded d L) ha false) fun π => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => cut_pay h p.1 p.2

end FromZero.Leaf
