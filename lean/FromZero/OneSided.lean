-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.AffinityPrice
public import FromZero.MaskedEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {ι κ γ : Type} {D : Finset ι} {E : Finset κ} {U : Finset γ}
    {p : ι → ℝ} {q : κ → ℝ} {f : ι → κ} {z : ι → ℝ}

def UnitLaw (D : Finset ι) (p : ι → ℝ) := (∀ i ∈ D, 0 ≤ p i) ∧ (∑ i ∈ D, p i) = 1

lemma UnitLaw.half {q : ι → ℝ} (hp : UnitLaw D p) (hq : UnitLaw D q) :
    UnitLaw D (fun i => (p i + q i)/2) := by
  refine ⟨fun i hi => div_nonneg (add_nonneg (hp.1 i hi) (hq.1 i hi)) (by norm_num),?_⟩
  rw [← Finset.sum_div,Finset.sum_add_distrib,hp.2,hq.2]
  norm_num

lemma UnitLaw.loss {q : ι → ℝ} (hp : UnitLaw D p) (hq : UnitLaw D q) :
    affLoss D p q ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · refine sub_nonneg.mpr ((affinity_le_sqrt_sum_mul_sum D p q hp.1 hq.1).trans ?_)
    simp [hp.2,hq.2]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)

lemma UnitLaw.subsum (hq : UnitLaw E q) (hmap : ∀ i ∈ D, f i ∈ E)
    (hinj : Set.InjOn f (↑D : Set ι)) :
    (∑ i ∈ D, q (f i)) ≤ 1 := by
  classical
  rw [← Finset.sum_image hinj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => hq.1 j hj)) hq.2.le
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact hmap i hi

def reachedCost (p : ι → ℝ) (q : κ → ℝ) (f : ι → κ) (z : ι → ℝ) (i : ι) :=
  if p i ≠ 0 ∧ q (f i) ≠ 0 then z i else 0

lemma valid_cost {y : ℝ} (h : y ≤ affLoss D p (q ∘ f) +
    ∑ i ∈ D, Real.sqrt (p i * q (f i)) * z i) :
    y ≤ affLoss D p (q ∘ f) +
      ∑ i ∈ D, Real.sqrt (p i * q (f i)) * reachedCost p q f z i := by
  refine h.trans_eq (congrArg (affLoss D p (q ∘ f) + ·) (Finset.sum_congr rfl fun i _ => ?_))
  by_cases hp : p i = 0
  · simp [hp]
  by_cases hq : q (f i) = 0 <;> simp [reachedCost,hp,hq]

theorem one_sided_chain (hp : UnitLaw D p) (hq : UnitLaw E q)
    (hmap : ∀ i ∈ D, f i ∈ E) (hinj : Set.InjOn f (↑D : Set ι))
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : y ≤ affLoss D p (q ∘ f) + ∑ i ∈ D, Real.sqrt (p i * q (f i)) * z i)
    (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i ∈ D, p i ≠ 0 → 0 ≤ a i)
    (hb : ∀ j ∈ E, q j ≠ 0 → 0 ≤ b j)
    (hc : ∀ i ∈ D, p i ≠ 0 → q (f i) ≠ 0 →
      lossCost (z i) ≤ a i ∧ lossCost (z i) ≤ b (f i)) :
    lossCost y ≤ 8 * affLoss D p (q ∘ f) + ∑ i ∈ D, p i * a i ∧
    lossCost y ≤ 8 * affLoss D p (q ∘ f) + ∑ j ∈ E, q j * b j := by
  classical
  have hg : ∀ i ∈ D, 0 ≤ (q ∘ f) i := fun i hi => hq.1 _ (hmap i hi)
  have he := valid_cost h
  have hs : (∑ i ∈ D, (q ∘ f) i) ≤ 1 := hq.subsum hmap hinj
  constructor
  · refine (lossCost_chain hp.1 hg hp.2.le hs hy he).trans (add_le_add le_rfl
      (Finset.sum_le_sum fun i hi => ?_))
    by_cases h₁ : p i = 0
    · simp [h₁]
    apply mul_le_mul_of_nonneg_left _ (hp.1 i hi)
    by_cases h₂ : q (f i) = 0
    · simpa [reachedCost,h₂,lossCost] using ha i hi h₁
    simpa [reachedCost,h₁,h₂] using (hc i hi h₁ h₂).1
  have heq : affLoss D p (q ∘ f) = affLoss D (q ∘ f) p := by
    unfold affLoss
    exact congrArg (fun x => 1-x) (Finset.sum_congr rfl fun _ _ => congrArg Real.sqrt (mul_comm _ _))
  rw [heq] at he ⊢
  have he' : y ≤ affLoss D (q ∘ f) p + ∑ i ∈ D,
      Real.sqrt ((q ∘ f) i * p i) * reachedCost p q f z i := by
    simpa only [Function.comp_apply,mul_comm (p _) (q _)] using he
  refine (lossCost_chain hg hp.1 hs hp.2.le hy he').trans (add_le_add le_rfl ?_)
  have hsub : D.image f ⊆ E := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hmap i hi
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases h₂ : q (f i) = 0
    · simp [h₂]
    apply mul_le_mul_of_nonneg_left _ (hg i hi)
    by_cases h₁ : p i = 0
    · simpa [reachedCost,h₁,lossCost] using hb _ (hmap i hi) h₂
    simpa [reachedCost,h₁,h₂] using (hc i hi h₁ h₂).2
  intro j hj _
  by_cases h₀ : q j = 0
  · simp [h₀]
  exact mul_nonneg (hq.1 j hj) (hb j hj h₀)

end FromZero.Match
