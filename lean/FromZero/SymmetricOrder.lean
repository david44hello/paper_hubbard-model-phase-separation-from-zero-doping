-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Circuit
public import ExactHubbard.Assembly
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Additivity in the generator follows from the difference identity. -/
lemma bracket_plus_left (A B C : Family d L) :
    bracket (A+B) C = bracket A C + bracket B C := by
  rw [← sub_eq_iff_eq_add,← bracket_diff_left,add_sub_cancel_right]

lemma bracket_diff_right (A B C : Family d L) :
    bracket A (B-C) = bracket A B - bracket A C := by
  rw [eq_sub_iff_add_eq,← bracket_plus_right,sub_add_cancel]

/-- Sum of the generators in a list of layers. -/
def sumA (xs : List (Family d L × Family d L)) : Family d L :=
  (xs.map Prod.fst).sum

/-- Sum of the families removed by the layers. -/
def sumV (xs : List (Family d L × Family d L)) : Family d L :=
  (xs.map Prod.snd).sum

lemma sumA_nil : sumA (d := d) (L := L) [] = 0 := by
  simp [sumA]

lemma sumV_nil : sumV (d := d) (L := L) [] = 0 := by
  simp [sumV]

lemma sumA_cons (p : Family d L × Family d L)
    (xs : List (Family d L × Family d L)) :
    sumA (p :: xs) = p.1 + sumA xs := by
  simp only [sumA,List.map_cons,List.sum_cons]

lemma sumV_cons (p : Family d L × Family d L)
    (xs : List (Family d L × Family d L)) :
    sumV (p :: xs) = p.2 + sumV xs := by
  simp only [sumV,List.map_cons,List.sum_cons]

lemma sumA_append (xs ys : List (Family d L × Family d L)) :
    sumA (xs ++ ys) = sumA xs + sumA ys := by
  simp only [sumA,List.map_append,List.sum_append]

lemma sumV_append (xs ys : List (Family d L × Family d L)) :
    sumV (xs ++ ys) = sumV xs + sumV ys := by
  simp only [sumV,List.map_append,List.sum_append]

lemma sumA_reverse (xs : List (Family d L × Family d L)) :
    sumA xs.reverse = sumA xs := by
  unfold sumA
  rw [List.map_reverse,List.sum_reverse]

lemma sumV_reverse (xs : List (Family d L × Family d L)) :
    sumV xs.reverse = sumV xs := by
  unfold sumV
  rw [List.map_reverse,List.sum_reverse]

/-- Propagate the constant family `B` and its first commutator
correction `Q` through the layers in list order. Each generator acts
on the constant family present immediately before its own removal. -/
def firstOrder : List (Family d L × Family d L) →
    Family d L × Family d L → Family d L × Family d L
  | [], z => z
  | p :: xs, z =>
    firstOrder xs
      (z.1 - p.2, z.2 + bracket p.1 z.1 - (2:ℂ)⁻¹ • bracket p.1 p.2)

lemma firstOrder_nil (z : Family d L × Family d L) :
    firstOrder [] z = z := rfl

lemma firstOrder_cons (p : Family d L × Family d L)
    (xs : List (Family d L × Family d L)) (B Q : Family d L) :
    firstOrder (p :: xs) (B,Q) =
      firstOrder xs
        (B - p.2, Q + bracket p.1 B - (2:ℂ)⁻¹ • bracket p.1 p.2) := rfl

lemma firstOrder_singleton (A V₀ B Q : Family d L) :
    firstOrder [(A,V₀)] (B,Q) =
      (B - V₀, Q + bracket A B - (2:ℂ)⁻¹ • bracket A V₀) := rfl

/-- Concatenation processes the entire first list before the second. -/
theorem firstOrder_append (xs ys : List (Family d L × Family d L))
    (z : Family d L × Family d L) :
    firstOrder (xs ++ ys) z = firstOrder ys (firstOrder xs z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.cons_append,firstOrder,ih]

/-- The order-dependent correction contains half the bracket within
each layer and the full bracket of every later generator with every
earlier removal. -/
def orderedCorrection : List (Family d L × Family d L) → Family d L
  | [] => 0
  | p :: xs =>
    (2:ℂ)⁻¹ • bracket p.1 p.2 + bracket (sumA xs) p.2 +
      orderedCorrection xs

lemma orderedCorrection_nil :
    orderedCorrection (d := d) (L := L) [] = 0 := rfl

lemma orderedCorrection_cons (p : Family d L × Family d L)
    (xs : List (Family d L × Family d L)) :
    orderedCorrection (p :: xs) =
      (2:ℂ)⁻¹ • bracket p.1 p.2 + bracket (sumA xs) p.2 +
        orderedCorrection xs := rfl

lemma orderedCorrection_singleton (p : Family d L × Family d L) :
    orderedCorrection [p] = (2:ℂ)⁻¹ • bracket p.1 p.2 := by
  rw [orderedCorrection_cons,sumA_nil,Fuse.bracket_zero_a,
    orderedCorrection_nil,add_zero,add_zero]

/-- The mixed terms across a concatenation pair the generators of
the second list with the removals of the first list. -/
theorem orderedCorrection_append (xs ys : List (Family d L × Family d L)) :
    orderedCorrection (xs ++ ys) =
      orderedCorrection xs + orderedCorrection ys +
        bracket (sumA ys) (sumV xs) := by
  induction xs with
  | nil =>
    simp only [List.nil_append,orderedCorrection_nil,sumV_nil,
      Fuse.bracket_zero_b,zero_add,add_zero]
  | cons p xs ih =>
    rw [List.cons_append,orderedCorrection_cons,orderedCorrection_cons,
      sumA_append,sumV_cons,ih,bracket_plus_left,bracket_plus_right]
    abel

/-- Exact expansion for an arbitrary ordering. All dependence on the
ordering is confined to `orderedCorrection`. -/
theorem firstOrder_formula (xs : List (Family d L × Family d L))
    (B Q : Family d L) :
    firstOrder xs (B,Q) =
      (B - sumV xs, Q + bracket (sumA xs) B - orderedCorrection xs) := by
  induction xs generalizing B Q with
  | nil =>
    simp only [firstOrder_nil,sumA_nil,sumV_nil,orderedCorrection_nil,
      Fuse.bracket_zero_a,sub_zero,add_zero]
  | cons p xs ih =>
    rw [firstOrder_cons,ih,sumA_cons,sumV_cons,orderedCorrection_cons,
      bracket_diff_right,bracket_plus_left,Prod.mk.injEq]
    constructor <;> abel

/-- Reversal supplies the complementary mixed terms. Each within-layer
bracket occurs twice with coefficient one half, and each ordered pair
of distinct positions contributes once to the full bracket. -/
theorem orderedCorrection_add_reverse
    (xs : List (Family d L × Family d L)) :
    orderedCorrection xs + orderedCorrection xs.reverse =
      bracket (sumA xs) (sumV xs) := by
  induction xs with
  | nil =>
    simp only [List.reverse_nil,orderedCorrection_nil,sumA_nil,
      Fuse.bracket_zero_a,add_zero]
  | cons p xs ih =>
    rw [List.reverse_cons,orderedCorrection_append,
      orderedCorrection_singleton,sumV_reverse,orderedCorrection_cons]
    have hs : sumA [p] = p.1 := by
      rw [sumA_cons,sumA_nil,add_zero]
    rw [hs,sumA_cons,sumV_cons,bracket_plus_left,
      bracket_plus_right,bracket_plus_right]
    calc
      _ = ((2:ℂ)⁻¹ • bracket p.1 p.2 + (2:ℂ)⁻¹ • bracket p.1 p.2 +
            bracket p.1 (sumV xs)) +
          (bracket (sumA xs) p.2 +
            (orderedCorrection xs + orderedCorrection xs.reverse)) := by
            abel
      _ = _ := by
        rw [ih,← two_smul ℂ,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

/-- For a palindrome the two complementary corrections coincide. -/
theorem orderedCorrection_palindrome
    {xs : List (Family d L × Family d L)} (h : xs.reverse = xs) :
    orderedCorrection xs = (2:ℂ)⁻¹ • bracket (sumA xs) (sumV xs) := by
  have hr := orderedCorrection_add_reverse xs
  rw [h] at hr
  rw [← hr,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

/-- The order-two commutator identity for a palindromic sequence of
layers. The two retained coefficients depend only on the summed
generator and the summed removal. -/
theorem firstOrder_palindrome
    {xs : List (Family d L × Family d L)} (h : xs.reverse = xs)
    (B Q : Family d L) :
    firstOrder xs (B,Q) =
      (B - sumV xs,
        Q + bracket (sumA xs) B - (2:ℂ)⁻¹ • bracket (sumA xs) (sumV xs)) := by
  rw [firstOrder_formula,orderedCorrection_palindrome h]

/-- A palindromic sequence has the same first-order action as the
single layer formed by summing both components. -/
theorem firstOrder_palindrome_singleton
    {xs : List (Family d L × Family d L)} (h : xs.reverse = xs)
    (z : Family d L × Family d L) :
    firstOrder xs z = firstOrder [(sumA xs,sumV xs)] z := by
  rcases z with ⟨B,Q⟩
  rw [firstOrder_palindrome h,firstOrder_singleton]

/-- Identification with the constant and linear coefficients of the
corrected family series for the summed layer. -/
theorem firstOrder_palindrome_corrTerm
    {xs : List (Family d L × Family d L)} (h : xs.reverse = xs)
    (B Q : Family d L) :
    firstOrder xs (B,Q) =
      (corrTerm (sumA xs) B (sumV xs) 0,
        Q + corrTerm (sumA xs) B (sumV xs) 1) := by
  rw [firstOrder_palindrome h,corr_zero,corr_one,add_sub_assoc]

/-- If the layers partition a generator and its high part, the
palindromic sequence recovers both initial coefficients of the
corresponding rotation step. -/
theorem firstOrder_palindrome_stepTerm
    {xs : List (Family d L × Family d L)} (h : xs.reverse = xs)
    (U : ℝ) (B Q : Family d L)
    (ha : sumA xs = generator U B) (hv : sumV xs = high B) :
    firstOrder xs (B,Q) = (stepTerm U B 0, Q + stepTerm U B 1) := by
  simp only [firstOrder_palindrome_corrTerm h,ha,hv,stepTerm]

end Circuit

end FromZero
