-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Batch
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {s : G.Record} {j : ℕ} {x : V d L}

abbrev ReadCost (d : Dim) (L : ℕ) := ℕ → V d L → Mark → Occupation d L → ℝ

def accumulated (F : ReadCost d L) (s : G.Record) (X : Occupation d L) :=
  ∑ i : Fin (G.k+1), ∑ a ∈ G.centers i, F i a (s i a) X

lemma write_sum (hj : j ≤ G.k) (hx : x ∈ G.centers j) (hs : G.tag s j x = .none)
    (F : ReadCost d L) (hn : ∀ i a X, F i a .none X = 0) (m : Mark) (X : Occupation d L) :
    accumulated G F (writeMark G s j x m) X = F j x m X + accumulated G F s X := by
  let z : Fin (G.k+1) := ⟨j,by omega⟩
  have h0 : s z x = .none := by rw [Layout.tag,dite_eq_left hj] at hs; exact hs
  have he (i : Fin (G.k+1)) (a : V d L) :
      F i a (writeMark G s j x m i a) X =
      (if i = z then if a = x then F j x m X else 0 else 0) + F i a (s i a) X := by
    by_cases hi : i = z
    · subst i
      by_cases ha : a = x
      · subst a; simp [writeMark,fill,z,show s ⟨j,by omega⟩ x = .none from h0,hn]
      · simp [writeMark,fill,ha]
    · have hv : i.val ≠ j := fun h => hi (Fin.ext h)
      simp [writeMark,fill,hi,hv]
  simp only [accumulated,he,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single z]
  · simp [show x ∈ G.centers z from hx]
  · intro i _ hi; simp [hi]
  · simp

lemma write_amplitude (hj : j ≤ G.k) (hx : x ∈ G.centers j) (hs : G.tag s j x = .none)
    (U b c : ℝ) (m : Mark) (X : Occupation d L) :
    amp G U b c (writeMark G s j x m) X =
    factor G U b c j x X m * amp G U b c s X := by
  let z : Fin (G.k+1) := ⟨j,by omega⟩
  let w := fun (i : Fin (G.k+1)) a l => factor G U b c i a X l
  have h0 : s z x = .none := by rw [Layout.tag,dite_eq_left hj] at hs; exact hs
  have he (i : Fin (G.k+1)) (a : V d L) :
      w i a (writeMark G s j x m i a) =
      (if i = z then if a = x then w z x m else 1 else 1) * w i a (s i a) := by
    by_cases hi : i = z
    · subst i
      by_cases ha : a = x
      · subst a
        rw [h0,show writeMark G s j x m z x = m by simp [z,writeMark,fill]]
        simp [w,factor]
      · simp [writeMark,fill,ha]
    · have hv : i.val ≠ j := fun h => hi (Fin.ext h)
      simp [writeMark,fill,hi,hv]
  unfold w at he
  simp only [amp,he,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single z]
  · simp [show x ∈ G.centers z from hx,z]
  · intro i _ hi; simp [hi]
  · simp

def outcome (U b c : ℝ) (j : ℕ) (x : V d L) (m : Mark) (ψ : Vec d L) :=
  weighted (d := d) (fun X => factor G U b c j x X m) ψ

lemma write_localized (hj : j ≤ G.k) (hx : x ∈ G.centers j) (hs : G.tag s j x = .none)
    (U b c : ℝ) (m : Mark) (ψ : Vec d L) :
    branch G U b c (writeMark G s j x m) ψ =
      outcome G U b c j x m (branch G U b c s ψ) := by
  ext X
  change (amp G U b c (writeMark G s j x m) X:ℂ)*ψ X =
    (factor G U b c j x X m:ℂ)*((amp G U b c s X:ℂ)*ψ X)
  rw [write_amplitude G hj hx hs,Complex.ofReal_mul,mul_assoc]

lemma outcome_mass (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (U b c : ℝ) (ψ : Vec d L) (X : Occupation d L) :
    ∑ m ∈ labels j, ‖outcome G U b c j x m ψ X‖^2 = ‖ψ X‖^2 := by
  have he := chance_sum G U b c X ⟨j,Nat.lt_succ_of_le hj⟩ x
  have hh : (∑ m ∈ labels j, (factor G U b c j x X m)^2) = 1 := by
    simpa only [chance,hx,ite_true,labels,Finset.sum_filter] using he
  rw [← one_mul (‖ψ X‖^2),← hh,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ‖(factor G U b c j x X m:ℂ)*ψ X‖^2 = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

end FromZero.Record
