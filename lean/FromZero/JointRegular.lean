-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedRegular
public import FromZero.VarPair
public import FromZero.SeedRange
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

lemma joint_good (I : SetOfSites d L) {f : V d L → ℝ}
    {r : ℕ} (hc : 2 ≤ C)
    (h : (singles f).good d.toNat r (distance (d := d)) C κ) :
    (surfaceSeeds I f).good d.toNat r (distance (d := d)) C κ := by
  have hC : 1 ≤ C := by linarith
  have hnn := separation_nn I
  have hlip := separation_lip I
  have hb (x y : V d L) := ((pairCut_bounded (d := d) (L := L) (hnn x)).2 x y)
  have hp (x y : V d L) : 1 ≤ (1 + distance (d := d) x y)^(2*d.toNat+2) :=
    one_le_pow₀ (le_add_of_nonneg_right (distance_nonneg (d := d) x y))
  refine ⟨⟨h.1.1,?_⟩,h.2.1,h.2.2.1,h.2.2.2.1,?_,?_,?_⟩
  · intro x y
    by_cases hi : I.Nonempty
    · simpa only [surfaceSeeds,hi,ite_true] using hb x y
    simp [surfaceSeeds,hi]
  · intro x y u v
    by_cases hi : I.Nonempty
    · simp only [surfaceSeeds,hi,ite_true]
      refine (variable_pair_bound hnn hlip x y u v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (hb x y).1
      rw [mul_assoc C]
      exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans (hp x u))
        (zero_le_one.trans (hp y v))) hC
    simp [surfaceSeeds,hi]
  · intro x y
    by_cases hi : I.Nonempty
    · simp only [Seeds.base,surfaceSeeds,hi,ite_true]
      have h₁ := pairCut_base_le_pair (hnn x) x y
      have h₂ := variable_pair_base hnn hlip x y
      dsimp only [Seeds.base] at h₁ h₂
      exact (add_le_add h₁ h₂).trans (by
        rw [← _root_.two_mul]
        exact mul_le_mul_of_nonneg_right hc (hb x y).1)
    simp [Seeds.base,surfaceSeeds,hi]
  intro x y
  by_cases hi : I.Nonempty
  · simp only [Seeds.base,surfaceSeeds,hi,ite_true]
    have h₁ := variable_pair_base hnn hlip x y
    have h₂ := pairCut_pair_le (hnn x) x x x y
    rw [distance_self (d := d),add_zero,one_pow,one_mul] at h₂
    refine (h₁.trans h₂).trans (mul_le_mul_of_nonneg_right ?_ (hb x x).1)
    exact (pow_le_pow_right₀
      (le_add_of_nonneg_right (distance_nonneg (d := d) x y)) (by omega)).trans
      (le_mul_of_one_le_left (zero_le_one.trans (hp x y)) hC)
  simp [Seeds.base,surfaceSeeds,hi]

end FromZero.Leaf
