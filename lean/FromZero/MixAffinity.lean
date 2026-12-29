-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Changes
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {ι γ : Type} [DecidableEq γ]

/-- One minus the affinity of two finite families of masses. -/
def affLoss (D : Finset ι) (p q : ι → ℝ) :=
  1 - ∑ i ∈ D, Real.sqrt (p i * q i)

/-- For probability masses, twice the affinity loss is the squared
Euclidean distance between the square roots of the masses. -/
lemma two_mul_affLoss_eq_sum_sq (D : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hq : ∀ i ∈ D, 0 ≤ q i)
    (hp' : ∑ i ∈ D, p i = 1) (hq' : ∑ i ∈ D, q i = 1) :
    2 * affLoss D p q =
      ∑ i ∈ D, (Real.sqrt (p i) - Real.sqrt (q i))^2 := by
  calc
    2 * affLoss D p q =
        ∑ i ∈ D, (p i + q i - 2 * Real.sqrt (p i * q i)) := by
      rw [affLoss, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp', hq']
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Real.sqrt_mul (hp i hi), sub_sq, Real.sq_sqrt (hp i hi),
        Real.sq_sqrt (hq i hi)]
      ring

/-- The squared Hellinger triangle inequality with factor two. -/
theorem affLoss_triangle (D : Finset ι) (p q r : ι → ℝ)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hq : ∀ i ∈ D, 0 ≤ q i) (hr : ∀ i ∈ D, 0 ≤ r i)
    (hp' : ∑ i ∈ D, p i = 1) (hq' : ∑ i ∈ D, q i = 1) (hr' : ∑ i ∈ D, r i = 1) :
    affLoss D p r ≤ 2*affLoss D p q + 2*affLoss D q r := by
  suffices hs : 2 * affLoss D p r ≤
      2 * (2 * affLoss D p q) + 2 * (2 * affLoss D q r) by
    linarith only [hs]
  rw [two_mul_affLoss_eq_sum_sq D p r hp hr hp' hr',
    two_mul_affLoss_eq_sum_sq D p q hp hq hp' hq',
    two_mul_affLoss_eq_sum_sq D q r hq hr hq' hr',
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (Real.sqrt (p i) - 2 * Real.sqrt (q i) + Real.sqrt (r i))]

/-- Cauchy-Schwarz for the affinity of two nonnegative finite measures.
The masses need not be normalized. -/
lemma affinity_le_sqrt_sum_mul_sum (D : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hq : ∀ i ∈ D, 0 ≤ q i) :
    (∑ i ∈ D, Real.sqrt (p i * q i)) ≤
      Real.sqrt ((∑ i ∈ D, p i) * (∑ i ∈ D, q i)) := by
  have hs (g : ι → ℝ) (hg : ∀ i ∈ D, 0 ≤ g i) :
      (∑ i ∈ D, Real.sqrt (g i) ^ 2) = ∑ i ∈ D, g i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq D
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))
  rw [hs p hp, hs q hq] at hcs
  calc
    (∑ i ∈ D, Real.sqrt (p i * q i)) =
        ∑ i ∈ D, Real.sqrt (p i) * Real.sqrt (q i) :=
      Finset.sum_congr rfl fun i hi => Real.sqrt_mul (hp i hi) _
    _ ≤ _ := Real.le_sqrt_of_sq_le hcs

omit [DecidableEq γ] in
/-- Mixing both families with the same probability weights bounds the
affinity loss by the weighted average of the individual losses. -/
theorem affLoss_mix (D : Finset ι) (E : Finset γ) (a : ι → ℝ) (p q : ι → γ → ℝ)
    (ha : ∀ i ∈ D, 0 ≤ a i) (ha' : ∑ i ∈ D, a i = 1)
    (hp : ∀ i ∈ D, ∀ x ∈ E, 0 ≤ p i x) (hq : ∀ i ∈ D, ∀ x ∈ E, 0 ≤ q i x) :
    affLoss E (fun x => ∑ i ∈ D, a i * p i x) (fun x => ∑ i ∈ D, a i * q i x) ≤
      ∑ i ∈ D, a i * affLoss E (p i) (q i) := by
  have havg : (∑ i ∈ D, a i * affLoss E (p i) (q i)) =
      1 - ∑ x ∈ E, ∑ i ∈ D, a i * Real.sqrt (p i x * q i x) := by
    simp only [affLoss, mul_sub, mul_one, Finset.sum_sub_distrib, ha',
      Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [havg, affLoss]
  refine sub_le_sub_left ?_ _
  refine Finset.sum_le_sum fun x hx => ?_
  calc
    (∑ i ∈ D, a i * Real.sqrt (p i x * q i x)) =
        ∑ i ∈ D, Real.sqrt ((a i * p i x) * (a i * q i x)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show (a i * p i x) * (a i * q i x) =
          a i ^ 2 * (p i x * q i x) by ring,
        Real.sqrt_mul (sq_nonneg (a i)), Real.sqrt_sq (ha i hi)]
    _ ≤ _ := affinity_le_sqrt_sum_mul_sum D
      (fun i => a i * p i x) (fun i => a i * q i x)
      (fun i hi => mul_nonneg (ha i hi) (hp i hi x hx))
      (fun i hi => mul_nonneg (ha i hi) (hq i hi x hx))

/-- Pushing both measures forward along the same map can only decrease
the affinity loss. Apply Cauchy-Schwarz separately on each fiber. -/
theorem affLoss_push (D : Finset ι) (E : Finset γ) (p q : ι → ℝ) (f : ι → γ)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hq : ∀ i ∈ D, 0 ≤ q i)
    (h : ∀ i ∈ D, f i ∈ E) :
    affLoss E (fun x => ∑ i ∈ D, if f i = x then p i else 0)
      (fun x => ∑ i ∈ D, if f i = x then q i else 0) ≤ affLoss D p q := by
  unfold affLoss
  refine sub_le_sub_left ?_ _
  calc
    (∑ i ∈ D, Real.sqrt (p i * q i)) =
        ∑ x ∈ E, ∑ i ∈ D, if f i = x then Real.sqrt (p i * q i) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [h i hi]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa only [Finset.sum_filter] using
        affinity_le_sqrt_sum_mul_sum (D.filter fun i => f i = x) p q
          (fun i hi => hp i (Finset.mem_filter.mp hi).1)
          (fun i hi => hq i (Finset.mem_filter.mp hi).1)

end FromZero.Match
