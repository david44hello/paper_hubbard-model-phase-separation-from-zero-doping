-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.WeightedVariation
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

def insideMarks (X B : Config A) (π τ : Pairs A) (g : A → ℝ) :=
  ∑ x ∈ marks X π, if Disjoint (component π τ (false,x)) B then 0 else g x

private lemma sum_opposite_component_weight
    {X : Config A} {π τ : Pairs A}
    (hπ : Valid X π) (hτ : Valid X τ)
    (g : A → ℝ) (F : Config A → ℝ) :
    (∑ x ∈ marks X π,
      (∑ y ∈ marks X τ ∩ holes (component π τ (false,x)), g y) *
        F (component π τ (false,x))) =
      ∑ y ∈ marks X τ, g y * F (component τ π (false,y)) := by
  let o : ∀ x : A, x ∈ marks X π → A :=
    fun x hx => Classical.choose (exists_opposite_mark hπ hτ hx)
  have ho (x : A) (hx : x ∈ marks X π) :
      o x hx ∈ marks X τ ∧
        component τ π (false,o x hx) = component π τ (false,x) :=
    Classical.choose_spec (exists_opposite_mark hπ hτ hx)
  refine Finset.sum_bij o ?_ ?_ ?_ ?_
  · intro x hx
    exact (ho x hx).1
  · intro x hx z hz heq
    apply mark_component_injOn hπ hτ hx hz
    calc
      component π τ (false,x) =
          component τ π (false,o x hx) := (ho x hx).2.symm
      _ = component τ π (false,o z hz) :=
        congrArg (fun a => component τ π (false,a)) heq
      _ = component π τ (false,z) := (ho z hz).2
  · intro y hy
    obtain ⟨x, hx, hcomp⟩ := exists_opposite_mark hτ hπ hy
    refine ⟨x, hx, ?_⟩
    apply mark_component_injOn hτ hπ (ho x hx).1 hy
    exact (ho x hx).2.trans hcomp
  · intro x hx
    have hmark :
        marks X τ ∩ holes (component π τ (false,x)) = {o x hx} := by
      rw [← (ho x hx).2]
      exact (mark_path_endpoints hτ hπ (ho x hx).1).1
    rw [hmark, Finset.sum_singleton, (ho x hx).2]

private lemma insideMarks_sub_eq
    {X : Config A} (B : Config A) {π τ : Pairs A}
    (hπ : Valid X π) (hτ : Valid X τ) (g : A → ℝ) :
    insideMarks X B π τ g - insideMarks X B τ π g =
      ∑ x ∈ marks X π,
        if Disjoint (component π τ (false,x)) B then 0 else
          g x - ∑ y ∈ marks X τ ∩ holes (component π τ (false,x)), g y := by
  have hop :
      (∑ x ∈ marks X π,
        if Disjoint (component π τ (false,x)) B then 0 else
          ∑ y ∈ marks X τ ∩ holes (component π τ (false,x)), g y) =
        insideMarks X B τ π g := by
    simpa only [insideMarks, mul_ite, mul_zero, mul_one] using
      sum_opposite_component_weight hπ hτ g
        (fun D => if Disjoint D B then (0 : ℝ) else 1)
  rw [← hop, insideMarks, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hd : Disjoint (component π τ (false,x)) B <;> simp [hd]

private lemma meeting_marks_card_le
    {X B : Config A} {π τ : Pairs A}
    (hπ : Valid X π) (hτ : Valid X τ) :
    ((marks X π).filter
      (fun x => ¬Disjoint (component π τ (false,x)) B)).card ≤ B.card := by
  let S := (marks X π).filter
    (fun x => ¬Disjoint (component π τ (false,x)) B)
  have hex (x : A) (hx : x ∈ S) :
      ∃ u ∈ B, u ∈ component π τ (false,x) := by
    have hd : ¬Disjoint (component π τ (false,x)) B :=
      (Finset.mem_filter.mp hx).2
    by_contra! hn
    apply hd
    apply Finset.disjoint_left.mpr
    intro u hu huB
    exact hn u huB hu
  let f : A → Defect A := fun x =>
    if hx : x ∈ S then Classical.choose (hex x hx) else (false,x)
  have hf (x : A) (hx : x ∈ S) :
      f x ∈ B ∧ f x ∈ component π τ (false,x) := by
    simpa only [f, dite_eq_left hx] using Classical.choose_spec (hex x hx)
  have hinj : Set.InjOn f {x : A | x ∈ S} := by
    intro x hx y hy hxy
    apply mark_component_injOn hπ hτ
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
    calc
      component π τ (false,x) = component π τ (f x) :=
        (component_eq_of_mem (hf x hx).2).symm
      _ = component π τ (f y) := congrArg (component π τ) hxy
      _ = component π τ (false,y) := component_eq_of_mem (hf y hy).2
  change S.card ≤ B.card
  calc
    S.card = (S.image f).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ B.card := Finset.card_le_card (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact (hf x hx).1)

private lemma finite_sum_sq_le_card_mul_sum_sq
    {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ S, f x)^2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x)^2 := by
  have hn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y)^2 := by
    exact Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => sq_nonneg (f x - f y)
  have he :
      (∑ x ∈ S, ∑ y ∈ S, (f x - f y)^2) =
        2 * ((S.card : ℝ) * (∑ x ∈ S, (f x)^2) -
          (∑ x ∈ S, f x)^2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [he] at hn
  linarith

theorem inside_sq_le {X : Config A} (B : Config A) {π τ : Pairs A}
    (hπ : Valid X π) (hτ : Valid X τ) (g : A → ℝ) :
    (insideMarks X B π τ g - insideMarks X B τ π g)^2 ≤
      (B.card : ℝ) * ∑ x ∈ marks X π,
        let D := component π τ (false,x)
        if Disjoint D B then 0 else
          (g x - ∑ y ∈ marks X τ ∩ holes D, g y)^2 := by
  let S := (marks X π).filter
    (fun x => ¬Disjoint (component π τ (false,x)) B)
  let f : A → ℝ := fun x =>
    g x - ∑ y ∈ marks X τ ∩ holes (component π τ (false,x)), g y
  have hfilter (k : A → ℝ) :
      (∑ x ∈ S, k x) =
        ∑ x ∈ marks X π,
          if Disjoint (component π τ (false,x)) B then 0 else k x := by
    dsimp only [S]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hd : Disjoint (component π τ (false,x)) B <;> simp [hd]
  have hdiff :
      insideMarks X B π τ g - insideMarks X B τ π g =
        ∑ x ∈ S, f x := by
    rw [hfilter f]
    exact insideMarks_sub_eq B hπ hτ g
  have hcardNat : S.card ≤ B.card :=
    meeting_marks_card_le (B := B) hπ hτ
  have hcard : (S.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast hcardNat
  rw [hdiff]
  change (∑ x ∈ S, f x)^2 ≤
    (B.card : ℝ) * ∑ x ∈ marks X π,
      if Disjoint (component π τ (false,x)) B then 0 else (f x)^2
  rw [← hfilter (fun x => (f x)^2)]
  exact (finite_sum_sq_le_card_mul_sum_sq S f).trans
    (mul_le_mul_of_nonneg_right hcard
      (Finset.sum_nonneg fun x _ => sq_nonneg (f x)))

end FromZero.Match
