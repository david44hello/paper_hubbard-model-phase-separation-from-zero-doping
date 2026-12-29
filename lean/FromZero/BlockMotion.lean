-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BoundSetup
public import FromZero.GradLocal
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

def pathSum (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L)
    (Q : SetOfSites d L) (q : Bool) :=
  ∑ y ∈ Q, (pathAt G j x X y + if q then 0 else insertAt r G j x X y)

lemma pathSum_nonneg (ha : allowed (defects (d := d) X)) (r : ℕ) (G : Layout d L)
    (j : ℕ) (x : V d L) (Q : SetOfSites d L) (q : Bool) :
    0 ≤ pathSum r G j x X Q q := by
  refine Finset.sum_nonneg fun y _ => ?_
  obtain ⟨_,h₁,h₂⟩ := block_nonnegative G j x ha r y
  exact add_nonneg h₁ (by split; exact le_rfl; exact h₂)

lemma pathSum_eq (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L)
    (Q : SetOfSites d L) (q : Bool) :
    let W := blockLaw G j x
    let T := defects (d := d) X
    pathSum r G j x X Q q = activeSum W T (onSites Q) +
      extraOn W (distance (d := d)) r T Q q := by
  unfold pathSum pathAt insertAt
  rw [Finset.sum_add_distrib,activity_eq]
  cases q <;> simp [extraOn]

lemma cutoff_le_profile (G : Layout d L) (hg : Prescribed G)
    (hj : j ≤ G.k) (hx : x ∈ G.centers j) (y : V d L) :
    G.χsq j x y ∈ Set.Icc (0:ℝ) 1 ∧ G.χsq j x y ≤ 4 * (blockLaw G j x).seed.single y := by
  have h : G.χsq j x y ∈ Set.Icc (0:ℝ) 1 := by
    rw [profile_eq G hg hj hx]
    have hh := blockCutoff_mem_Icc (d := d) (q := G.q) (dvd_mul_left _ _) (level_dvd G hj) x y
    exact ⟨sq_nonneg _,pow_le_one₀ hh.1 hh.2⟩
  refine ⟨h,?_⟩
  change _ ≤ 4 * (profile G j x y / 4)
  by_cases hz : G.χsq j x y = 0
  · rw [hz]
    exact mul_nonneg (by norm_num) (div_nonneg (profile_nonnegative G j x y) (by norm_num))
  have hm : y ∈ G.support j x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  have h₁ := Whitney.torusDist_eq_zero_of_mem (d := d) hm
  rw [profile,decay,ite_eq_left (show (G.support j x).Nonempty from ⟨y,hm⟩),h₁]
  exact h.2.trans (by norm_num)

theorem count_split (hg : Prescribed G) (h : profileControl r M K G)
    (hj : j ≤ G.k) (hx : x ∈ G.centers j) (ha : allowed (defects (d := d) X))
    (hQ : Perturbation.Supported (d := d) r Q) (he : changes (d := d) Q q X Y) :
    |n G Y j x - n G X j x| ≤ excursionBound r M ∧
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ rough r G ∧ m ≤ ∑ y ∈ Q, gradAt r G j x X y ∧
      (n G Y j x - n G X j x)^2 ≤ M * (m + pathSum r G j x X Q q) := by
  let W := blockLaw G j x
  let T := defects (d := d) X
  let p := markProb W T
  let δ := gradOsc G j x Q
  have hp := mark_unit (block_pos G j x) (block_bounded G j x) ha
  obtain ⟨h₀,hl,hon,hprice⟩ := grad_local hg hj hx hQ p hp
  have hu := cutoff_le_profile G hg hj hx
  obtain ⟨h₁,h₂⟩ := (h j x).1 X ha Q hQ q Y he _ (fun y => (hu y).1)
    (fun y => (hu y).2) δ h₀ hon
  refine ⟨Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h₁),
    δ^2 * markSum W T Q, mul_nonneg (sq_nonneg _) (sum_mark_unit
      (block_pos G j x) (block_bounded G j x) ha Q).1,?_,?_,?_⟩
  · exact mul_le_mul (pow_le_pow_left₀ h₀.1 hl 2)
      ((sum_mark_unit (block_pos G j x) (block_bounded G j x) ha Q).2.trans
        (Nat.cast_le.mpr hQ.1)) (sum_mark_unit (block_pos G j x) (block_bounded G j x) ha Q).1
      (sq_nonneg _)
  · have p' : p = markProb (bare (d := d)) T := mark_eq_bare _ _
    unfold gradAt
    rw [← p']
    exact hprice
  · rw [pathSum_eq,← add_assoc]
    exact h₂

end FromZero.Record
