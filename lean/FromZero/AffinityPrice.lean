-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ChainAffinity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- A convex function of the affinity loss. Its curvature allows the
next-step cost to be averaged entirely under either of the two laws.
There is no multiplicative loss on the continuation term. -/
def lossCost (x : ℝ) := x + x^2

lemma lossCost_le (x : ℝ) : x ≤ lossCost x := le_add_of_nonneg_right (sq_nonneg x)

lemma lossCost_half {x y z : ℝ} (hx : 0 ≤ x) (h : x ≤ (y+z)/2) :
    lossCost x ≤ (lossCost y + lossCost z)/2 := by
  unfold lossCost
  linarith only [h,pow_le_pow_left₀ hx h 2,sq_nonneg (y-z)]

lemma root_price {p q y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    (1+2*y) * (Real.sqrt (p*q) * (z-y)) ≤
      p * lossCost z - p * lossCost y +
        9/4 * (p+q-2*Real.sqrt (p*q)) := by
  let a := Real.sqrt p
  let b := Real.sqrt q
  have hs : (1+2*y)^2 ≤ 9 := by
    nlinarith only [hy.1,hy.2,mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (b-a))
  have he : Real.sqrt (p*q) = a*b := Real.sqrt_mul hp _
  rw [he,← Real.sq_sqrt hp,← Real.sq_sqrt hq]
  change (1+2*y) * (a*b*(z-y)) ≤ a^2 * lossCost z - a^2 * lossCost y +
    9/4 * (a^2+b^2-2*(a*b))
  unfold lossCost
  linarith only [hh,sq_nonneg (2*a*(z-y)-(1+2*y)*(b-a))]

/-- A one-sided chain estimate. Missing probability in either family is
permitted, so the same inequality applies to a partial identification
of the possible outcomes of a growth step. -/
theorem lossCost_chain {ι : Type} {I : Finset ι} {p q z : ι → ℝ} {y : ℝ}
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ i ∈ I, 0 ≤ q i)
    (hp' : ∑ i ∈ I, p i ≤ 1) (hq' : ∑ i ∈ I, q i ≤ 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : y ≤ affLoss I p q + ∑ i ∈ I, Real.sqrt (p i * q i) * z i) :
    lossCost y ≤ 8 * affLoss I p q + ∑ i ∈ I, p i * lossCost (z i) := by
  have hs := Finset.sum_le_sum (s := I)
    (fun i hi => root_price (hp i hi) (hq i hi) hy (z i))
  simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul] at hs
  have hh : 0 ≤ affLoss I p q := by
    have ha := affinity_le_sqrt_sum_mul_sum I p q hp hq
    have hb := mul_le_mul hp' hq' (Finset.sum_nonneg hq) zero_le_one
    rw [one_mul] at hb
    exact sub_nonneg.mpr (ha.trans (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hb⟩))
  have h₁ : 0 ≤ 1+2*y := by linarith only [hy.1]
  have h₂ : lossCost y ≤ 9/4 := by
    unfold lossCost
    nlinarith only [hy.1,hy.2,mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have ht := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h₂)
  have hu : (1+2*y)*(1-y) ≤ 3 := by nlinarith only [hy.2,sq_nonneg y]
  have hv := mul_le_mul_of_nonneg_right hu hh
  have he := mul_le_mul_of_nonneg_left h h₁
  unfold affLoss at hh hv he ⊢
  linarith only [hs,hh,ht,hv,he,hq']

end FromZero.Match
