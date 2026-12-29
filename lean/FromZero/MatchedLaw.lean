-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NextLaw
public import FromZero.DiscountTail
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {ι κ γ : Type} {D : Finset ι} {E : Finset κ} {U : Finset γ}
    {p : ι → ℝ} {q : κ → ℝ} {f : ι → κ}

theorem matched_law (hp : UnitLaw D p) (hq : UnitLaw E q)
    (hmap : ∀ i ∈ D, f i ∈ E) (hinj : Set.InjOn f (↑D : Set ι))
    {r : ι → γ → ℝ} {s : κ → γ → ℝ}
    (hr : ∀ i ∈ D, p i ≠ 0 → UnitLaw U (r i))
    (hs : ∀ j ∈ E, q j ≠ 0 → UnitLaw U (s j))
    (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i ∈ D, p i ≠ 0 → 0 ≤ a i)
    (hb : ∀ j ∈ E, q j ≠ 0 → 0 ≤ b j)
    (hc : ∀ i ∈ D, p i ≠ 0 → q (f i) ≠ 0 →
      lossCost (affLoss U (r i) (s (f i))) ≤ a i ∧
      lossCost (affLoss U (r i) (s (f i))) ≤ b (f i)) :
    let y := affLoss U (fun x => ∑ i ∈ D, p i * r i x) (fun x => ∑ j ∈ E, q j * s j x)
    lossCost y ≤ 8 * affLoss D p (q ∘ f) + ∑ i ∈ D, p i * a i ∧
    lossCost y ≤ 8 * affLoss D p (q ∘ f) + ∑ j ∈ E, q j * b j := by
  have hh := affinity_chain U hmap hinj hp.1 hq.1 r s
    (fun i hi x hx => by
      by_cases h : p i = 0
      · simp [h]
      exact mul_nonneg (hp.1 i hi) ((hr i hi h).1 x hx))
    (fun j hj x hx => by
      by_cases h : q j = 0
      · simp [h]
      exact mul_nonneg (hq.1 j hj) ((hs j hj h).1 x hx))
  exact one_sided_chain (z := fun i => affLoss U (r i) (s (f i))) hp hq hmap hinj
    ((hp.mix hr).loss (hq.mix hs)) hh a b ha hb hc

lemma point_law [Fintype γ] (a : γ) : UnitLaw Finset.univ (fun x => ind (a = x)) := by
  refine ⟨fun _ _ => ind_nonnegative _,?_⟩
  rw [Finset.sum_eq_single a]
  · simp [ind]
  · exact fun x _ h => by simp [ind,Ne.symm h]
  simp

lemma point_price [Fintype γ] (a b : γ) :
    lossCost (affLoss Finset.univ (fun x => ind (a = x)) (fun x => ind (b = x))) ≤
      2*ind (a ≠ b) := by
  by_cases h : a = b
  · subst b
    rw [Clean.affLoss_self _ (fun x => ind_nonnegative _) (point_law a).2]
    simp [lossCost,ind]
  have hh := (point_law a).loss (point_law b)
  rw [show ind (a ≠ b) = 1 by simp [ind,h],mul_one]
  exact (add_le_add hh.2 (pow_le_pow_left₀ hh.1 hh.2 2)).trans (by norm_num)

theorem half_cost {p q r s : γ → ℝ} (hp : UnitLaw U p) (hq : UnitLaw U q)
    (hr : UnitLaw U r) (hs : UnitLaw U s) :
    lossCost (affLoss U (fun x => (p x + r x)/2) (fun x => (q x + s x)/2)) ≤
      (lossCost (affLoss U p q) + lossCost (affLoss U r s))/2 :=
  lossCost_half ((hp.half hr).loss (hq.half hs)).1
    (affLoss_half U p q r s hp.1 hq.1 hr.1 hs.1)

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X Y : Config A} {R R' : Rule A}

def remainderCost (W : Weights A) (X Y : Config A) (R R' : Rule A) :=
  lossCost (affLoss Finset.univ (remaining W X R) (remaining W Y R'))

theorem next_price (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (hr' : R'.valid Y) :
    remainderCost W X Y R R' ≤ ind (doubles R.S ≠ doubles R'.S) +
      (1/2:ℝ) * lossCost (affLoss Finset.univ (nextLaw W X R) (nextLaw W Y R')) := by
  rw [remainderCost,remaining_eq hw hs hr,remaining_eq hw hs hr']
  refine (half_cost (point_law _) (point_law _) (nextLaw_unit hw hs hr)
    (nextLaw_unit hw hs hr')).trans ?_
  linarith only [point_price (doubles R.S) (doubles R'.S)]

theorem coin_price (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (hr' : R'.valid Y) {T U : Config A}
    (ht : stepProb W X R T ≠ 0) (hu : stepProb W Y R' U ≠ 0) :
    lossCost (affLoss Finset.univ (afterCoin W X R T) (afterCoin W Y R' U)) ≤
      (remainderCost W X Y (R.next T true) (R'.next U true) +
       remainderCost W X Y (R.next T false) (R'.next U false))/2 :=
  half_cost (remaining_unit hw hs (stepProb_next_valid hw hs hr ht true))
    (remaining_unit hw hs (stepProb_next_valid hw hs hr' hu true))
    (remaining_unit hw hs (stepProb_next_valid hw hs hr ht false))
    (remaining_unit hw hs (stepProb_next_valid hw hs hr' hu false))

end FromZero.Match
