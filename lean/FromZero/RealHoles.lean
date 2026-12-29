-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Positivity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match Labels
variable {d : Dim} {L : ℕ} [NeZero L]

/-- The configuration keeps holes and double occupancies as distinct tags. -/
lemma extract_holes (X : Occupation d L) :
    holes (defects (d := d) X) = emptySites X := by
  ext x
  simp [holes,defects]

lemma extract_doubles (X : Occupation d L) :
    doubles (defects (d := d) X) = doublons (d := d) X := by
  ext x
  simp [doubles,defects]

lemma charge_count (X : Occupation d L) :
    (holes (defects (d := d) X)).card + X.card =
      (doubles (defects (d := d) X)).card + torusSites d L := by
  rw [extract_holes,extract_doubles]
  have hv : (∑ x : V d L, ((if (x,0) ∈ X then 1 else 0) +
      (if (x,1) ∈ X then 1 else 0) : ℕ)) = X.card := by
    have hv' : (∑ p : V d L × Fin 2, if p ∈ X then 1 else 0 : ℕ) = X.card := by
      simp
    rw [Fintype.sum_prod_type] at hv'
    simpa only [Fin.sum_univ_two] using hv'
  have hs (x : V d L) :
      (if x ∈ emptySites X then 1 else 0) +
      ((if (x,0) ∈ X then 1 else 0) + (if (x,1) ∈ X then 1 else 0)) =
      (if x ∈ doublons (d := d) X then 1 else 0) + (1:ℕ) := by
    by_cases h₀ : (x,0) ∈ X <;> by_cases h₁ : (x,1) ∈ X <;>
      simp [emptySites,doublons,h₀,h₁]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hs x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun x =>
    if x ∈ doublons (d := d) X then 1 else 0), hv] at hsum
  simpa [torusSites,V,Site] using hsum

lemma charge_allowed {X : Occupation d L} {h : ℕ} (hh : h ≤ torusSites d L)
    (hx : X.card = torusSites d L - h) :
    allowed (defects (d := d) X) ∧
    (holes (defects (d := d) X)).card = (doubles (defects (d := d) X)).card + h := by
  have hc := charge_count (d := d) X
  unfold allowed
  omega

lemma bare_bounded (d : Dim) (L : ℕ) [NeZero L] :
    (bare (d := d) (L := L)).seed.bounded := by simp [bare,law,Seeds.bounded]

lemma real_hole_total {X : Occupation d L} {h : ℕ} (hh : h ≤ torusSites d L)
    (hx : X.card = torusSites d L - h) :
    (∑ x, markProb (bare (d := d)) (defects (d := d) X) x) = (h:ℝ) := by
  obtain ⟨ha,he⟩ := charge_allowed (d := d) hh hx
  have hz := torus_mass (d := d) (bare_bounded d L) ha
  rw [he,Nat.cast_add,add_comm] at hz
  exact add_left_cancel hz

/-- The grid partition of unity counts every mark exactly once in total. -/
theorem total_on_cubes {X : Occupation d L} {h : ℕ} (hh : h ≤ torusSites d L)
    (hx : X.card = torusSites d L - h) {q : ℕ} (grid : Grid d L q) :
    (∑ z ∈ corners d L q, count (bare (d := d)) (defects (d := d) X)
       (fun x => grid.χ z x ^ 2)) = (h:ℝ) := by
  unfold count
  rw [Finset.sum_comm,← real_hole_total (d := d) hh hx]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul,grid.partition,one_mul]

/-- A void cell bounds the chance that any of its sites is a mark. -/
lemma on_void {q : ℕ} (grid : Grid d L q) {X : Occupation d L} {z : V d L}
    (hz : z ∈ corners d L q)
    (hv : count (bare (d := d)) (defects (d := d) X) (fun x => grid.χ z x ^ 2) ≤ 1/16)
    {x : V d L} (hx : x ∈ cube q z) :
    markProb (bare (d := d)) (defects (d := d) X) x ≤ 1/2 := by
  let p := markProb (bare (d := d)) (defects (d := d) X)
  have hp (y : V d L) : 0 ≤ p y := by
    apply bare_mean_nonnegative (d := d)
    intro π
    unfold ind
    split <;> simp
  have hl : 1/8 ≤ grid.χ z x ^ 2 := (show (1/8:ℝ) ≤ 1/2^d.toNat by
    cases d <;> norm_num [Dim.toNat]).trans (grid.onCube z hz x hx)
  have he : grid.χ z x ^ 2 * p x ≤ 1/16 :=
    (Finset.single_le_sum (f := fun y => grid.χ z y ^ 2 * p y)
      (fun y _ => mul_nonneg (sq_nonneg _) (hp y)) (Finset.mem_univ x)).trans hv
  change p x ≤ 1/2
  linarith only [he,mul_le_mul_of_nonneg_right hl (hp x)]

end FromZero
