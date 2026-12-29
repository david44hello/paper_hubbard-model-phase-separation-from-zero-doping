-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MixAffinity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {ι κ γ : Type}

/-- Cauchy-Schwarz for masses matched by an injection. The unmatched
mass on the right can only increase the upper bound. -/
lemma affinity_le_sqrt_sum_mul_sum_of_injOn
    {D : Finset ι} {E : Finset κ} {f : ι → κ}
    (hmap : ∀ i ∈ D, f i ∈ E) (hinj : Set.InjOn f (↑D : Set ι))
    (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i ∈ D, 0 ≤ a i) (hb : ∀ j ∈ E, 0 ≤ b j) :
    (∑ i ∈ D, Real.sqrt (a i * b (f i))) ≤
      Real.sqrt ((∑ i ∈ D, a i) * (∑ j ∈ E, b j)) := by
  have hsub : D.image f ⊆ E := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hmap i hi
  have hsum : (∑ i ∈ D, b (f i)) ≤ ∑ j ∈ E, b j := by
    calc
      (∑ i ∈ D, b (f i)) = ∑ j ∈ D.image f, b j := by
        rw [Finset.sum_image hinj]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j hj _ => hb j hj)
  refine (affinity_le_sqrt_sum_mul_sum D a (fun i => b (f i))
    ha (fun i hi => hb (f i) (hmap i hi))).trans ?_
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg ha))

/-- The affinity chain inequality for Proposition 4.1. Match the first
choices by an injection and charge the conditional losses with the
geometric means of the matched masses. No normalization is needed,
and the conditional entries on branches of zero mass are unrestricted. -/
theorem affinity_chain {D : Finset ι} {E : Finset κ} (U : Finset γ)
    {p : ι → ℝ} {q : κ → ℝ} {f : ι → κ}
    (hmap : ∀ i ∈ D, f i ∈ E) (hinj : Set.InjOn f (↑D : Set ι))
    (hp : ∀ i ∈ D, 0 ≤ p i) (hq : ∀ i ∈ E, 0 ≤ q i)
    (r : ι → γ → ℝ) (s : κ → γ → ℝ)
    (hr : ∀ i ∈ D, ∀ x ∈ U, 0 ≤ p i * r i x)
    (hs : ∀ i ∈ E, ∀ x ∈ U, 0 ≤ q i * s i x) :
    affLoss U (fun x => ∑ i ∈ D, p i * r i x) (fun x => ∑ i ∈ E, q i * s i x) ≤
      affLoss D p (q ∘ f) +
      ∑ i ∈ D, Real.sqrt (p i * q (f i)) * affLoss U (r i) (s (f i)) := by
  have he : affLoss D p (q ∘ f) +
      (∑ i ∈ D, Real.sqrt (p i * q (f i)) * affLoss U (r i) (s (f i))) =
      1 - ∑ x ∈ U, ∑ i ∈ D,
        Real.sqrt (p i * q (f i)) * Real.sqrt (r i x * s (f i) x) := by
    simp only [affLoss, Function.comp_apply, mul_sub, mul_one,
      Finset.sum_sub_distrib, Finset.mul_sum]
    rw [sub_add_sub_cancel, Finset.sum_comm (s := D) (t := U)]
  rw [he, affLoss]
  refine sub_le_sub_left ?_ _
  refine Finset.sum_le_sum fun x hx => ?_
  calc
    (∑ i ∈ D, Real.sqrt (p i * q (f i)) * Real.sqrt (r i x * s (f i) x)) =
        ∑ i ∈ D, Real.sqrt ((p i * r i x) * (q (f i) * s (f i) x)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Real.sqrt_mul (mul_nonneg (hp i hi) (hq (f i) (hmap i hi))),
        mul_mul_mul_comm]
    _ ≤ _ := affinity_le_sqrt_sum_mul_sum_of_injOn hmap hinj
      (fun i => p i * r i x) (fun j => q j * s j x)
      (fun i hi => hr i hi x hx) (fun j hj => hs j hj x hx)

/-- Joint convexity of the affinity loss for a common coin choice
with probabilities α and 1-α. The component masses need only be
nonnegative. -/
theorem affLoss_mix_two (U : Finset γ) {α : ℝ}
    (hα : α ∈ Set.Icc (0:ℝ) 1)
    (p₁ q₁ p₂ q₂ : γ → ℝ)
    (hp₁ : ∀ x ∈ U, 0 ≤ p₁ x) (hq₁ : ∀ x ∈ U, 0 ≤ q₁ x)
    (hp₂ : ∀ x ∈ U, 0 ≤ p₂ x) (hq₂ : ∀ x ∈ U, 0 ≤ q₂ x) :
    affLoss U (fun x => α * p₁ x + (1-α) * p₂ x)
      (fun x => α * q₁ x + (1-α) * q₂ x) ≤
      α * affLoss U p₁ q₁ + (1-α) * affLoss U p₂ q₂ := by
  let D : Finset Bool := {true,false}
  let a : Bool → ℝ := fun b => bif b then α else 1-α
  let P : Bool → γ → ℝ := fun b => bif b then p₁ else p₂
  let Q : Bool → γ → ℝ := fun b => bif b then q₁ else q₂
  have hne : true ≠ false := by simp
  have ha : ∀ b ∈ D, 0 ≤ a b := by
    intro b _
    cases b
    · exact sub_nonneg.mpr hα.2
    · exact hα.1
  have ha' : ∑ b ∈ D, a b = 1 := by
    simp only [D, Finset.sum_pair hne, a, Bool.cond_true, Bool.cond_false]
    ring
  have hP : ∀ b ∈ D, ∀ x ∈ U, 0 ≤ P b x := by
    intro b _
    cases b
    · exact hp₂
    · exact hp₁
  have hQ : ∀ b ∈ D, ∀ x ∈ U, 0 ≤ Q b x := by
    intro b _
    cases b
    · exact hq₂
    · exact hq₁
  simpa only [D, Finset.sum_pair hne, a, P, Q, Bool.cond_true, Bool.cond_false]
    using affLoss_mix D U a P Q ha ha' hP hQ

/-- The fair-coin specialization in the averaging form used by `future`. -/
theorem affLoss_half (U : Finset γ) (p₁ q₁ p₂ q₂ : γ → ℝ)
    (hp₁ : ∀ x ∈ U, 0 ≤ p₁ x) (hq₁ : ∀ x ∈ U, 0 ≤ q₁ x)
    (hp₂ : ∀ x ∈ U, 0 ≤ p₂ x) (hq₂ : ∀ x ∈ U, 0 ≤ q₂ x) :
    affLoss U (fun x => (p₁ x + p₂ x) / 2) (fun x => (q₁ x + q₂ x) / 2) ≤
      (affLoss U p₁ q₁ + affLoss U p₂ q₂) / 2 := by
  have half (a b : ℝ) :
      (1/2:ℝ) * a + (1-1/2) * b = (a+b) / 2 := by ring
  simpa only [half] using
    affLoss_mix_two U (α := 1/2) (by constructor <;> norm_num)
      p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂

end Match

end FromZero
