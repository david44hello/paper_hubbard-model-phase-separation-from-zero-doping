-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.CellSurface
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Condition
open WeakExchange
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq β]
    {μ : Law α} {ν : Law ι} {κ : ι → Law β} {v : α → β}

/-- The law of the observed vacancies, averaged over the spin labels,
is the image of the original occupation law under the vacancy map. -/
def Matches (μ : Law α) (v : α → β) (ν : Law ι) (κ : ι → Law β) :=
  ∀ w : β → ℝ, ν.mean (fun i => (κ i).mean w) = μ.mean (fun x => w (v x))

lemma fiber_mass (h : Matches μ v ν κ) (y : β) :
    ν.mean (fun i => (κ i).weight y) = (μ.map v).weight y := by
  simpa [Law.mean,Law.map,mul_ite] using h (fun z => if z = y then 1 else 0)

lemma fiber_pos (h : Matches μ v ν κ) {i : ι} (hi : 0 < ν.weight i) {y : β}
    (hy : 0 < (κ i).weight y) : 0 < (μ.map v).weight y := by
  rw [← fiber_mass h]
  exact (mul_pos hi hy).trans_le (Finset.single_le_sum (f := fun j => ν.weight j * (κ j).weight y)
    (fun j _ => mul_nonneg (ν.nonnegative j) ((κ j).nonnegative y)) (Finset.mem_univ i))

def liftWeight (μ : Law α) (v : α → β) (ν : Law ι) (κ : ι → Law β) (i : ι) (x : α) :=
  if 0 < ν.weight i then μ.weight x * ((κ i).weight (v x) / (μ.map v).weight (v x))
  else μ.weight x

lemma lift_project (h : Matches μ v ν κ) {i : ι} (hi : 0 < ν.weight i) (w : β → ℝ) :
    (∑ x, liftWeight μ v ν κ i x * w (v x)) = (κ i).mean w := by
  let t := fun y => ((κ i).weight y / (μ.map v).weight y) * w y
  refine Eq.trans (b := μ.mean (fun x => t (v x))) ?_ ?_
  · simp only [Law.mean,t,liftWeight,hi,ite_true,mul_assoc]
  rw [← Law.mean_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases ((κ i).nonnegative y).eq_or_lt with he|hp
  · simp [t,← he]
  unfold t
  rw [← mul_assoc,mul_div_cancel₀ _ (fiber_pos h hi hp).ne']

def liftLaw (h : Matches μ v ν κ) (i : ι) : Law α where
  weight := liftWeight μ v ν κ i
  nonnegative x := by
    unfold liftWeight
    split
    · exact mul_nonneg (μ.nonnegative x) (div_nonneg ((κ i).nonnegative _)
        ((μ.map v).nonnegative _))
    exact μ.nonnegative x
  total := by
    by_cases hi : 0 < ν.weight i
    · simpa using lift_project h hi (fun _ => 1)
    simpa [liftWeight,hi] using μ.total

lemma lift_support (h : Matches μ v ν κ) (i : ι) {x : α} (hx : 0 < (liftLaw h i).weight x) :
    0 < μ.weight x := by
  rcases (μ.nonnegative x).eq_or_lt with he|hp
  · simp [liftLaw,liftWeight,← he] at hx
  exact hp

lemma lift_marginal (h : Matches μ v ν κ) (x : α) :
    ν.mean (fun i => (liftLaw h i).weight x) = μ.weight x := by
  rcases (μ.nonnegative x).eq_or_lt with he|hp
  · simp [liftLaw,liftWeight,← he]
  have hv := (Law.weight_map_pos_iff μ v (v x)).mpr ⟨x,hp,rfl⟩
  have hh := fiber_mass h (v x)
  unfold Law.mean at hh ⊢
  rw [← show μ.weight x * ((∑ i, ν.weight i * (κ i).weight (v x)) /
      (μ.map v).weight (v x)) = μ.weight x by rw [hh,div_self hv.ne',mul_one]]
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (ν.nonnegative i).eq_or_lt with he|hi
  · simp [← he]
  simp only [liftLaw,liftWeight,hi,ite_true]
  ring

theorem lift_average (h : Matches μ v ν κ) (w : α → ℝ) :
    ν.mean (fun i => (liftLaw h i).mean w) = μ.mean w := by
  simp only [Law.mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  exact congrArg (· * w x) (lift_marginal h x)

end FromZero.Condition
