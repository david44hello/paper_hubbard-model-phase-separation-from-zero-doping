-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Full
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

def realProb (d : Dim) {L : ℕ} [NeZero L] (X : Occupation d L) :=
  markProb (bare (d := d)) (defects (d := d) X)

lemma realProb_nonneg (x : V d L) : 0 ≤ realProb d X x := by
  apply bare_mean_nonnegative (d := d)
  intro π
  unfold ind
  split <;> simp

def localSum (X : Occupation d L) (x : V d L) (A : SetOfSites d L) :=
  ∑ z ∈ A, G.grid.χ z x ^ 2 * realProb d X x

lemma localSum_nonneg (x : V d L) (A : SetOfSites d L) : 0 ≤ localSum G X x A :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (realProb_nonneg _)

lemma localSum_total (A : SetOfSites d L) (X : Occupation d L) :
    ∑ x : V d L, localSum G X x A = ∑ z ∈ A, n G X 0 z := by
  unfold localSum
  rw [Finset.sum_comm]
  simp only [n,base_profile,count,realProb]

lemma in_some_class {z : V d L} (s : G.Record) (hz : z ∈ G.centers 0) :
    z ∈ F G s ∨ z ∈ mixed G s ∨ z ∈ occupied G s ∨ z ∈ voids G s := by
  by_cases h : z ∈ N G s
  · have hf := ((in_cells G (s := s) fine z).mp h).2
    rcases hf with h|h|h|h
    · exact .inr (.inl ((in_cells G (s := s) (fun m => m = .thin ∨ m = .high) _).mpr
        ⟨hz,.inl h⟩))
    · exact .inr (.inl ((in_cells G (s := s) (fun m => m = .thin ∨ m = .high) _).mpr
        ⟨hz,.inr h⟩))
    · exact .inr (.inr (.inl ((in_cells G (s := s) (· = .low) _).mpr ⟨hz,h⟩)))
    · exact .inr (.inr (.inr ((in_cells G (s := s) (· = .negative) _).mpr ⟨hz,h⟩)))
  exact .inl (Finset.mem_sdiff.mpr ⟨hz,h⟩)

lemma charge_disjoint_bound (s : G.Record) (X : Occupation d L) (x : V d L) :
    realProb d X x ≤
      8 * (localSum G X x (F G s) + localSum G X x (mixed G s) +
        localSum G X x (occupied G s)) + (if x ∈ voidSites G s then realProb d X x else 0) := by
  have hp := realProb_nonneg (X := X) (d := d) x
  have h₁ := localSum_nonneg G (X := X) x (F G s)
  have h₂ := localSum_nonneg G (X := X) x (mixed G s)
  have h₃ := localSum_nonneg G (X := X) x (occupied G s)
  split
  · linarith
  rename_i hnv
  let z := cornerOf G.q x
  have hz : z ∈ corners d L G.q := cornerOf_mem_corners x
  have hx : x ∈ cube G.q z := mem_cube_cornerOf G.grid.positive x
  have ht : 1/8 ≤ G.grid.χ z x ^ 2 :=
    (show (1/8:ℝ) ≤ 1 / 2^d.toNat by cases d <;> norm_num [Dim.toNat]).trans
      (G.grid.onCube z hz x hx)
  have bound {A : SetOfSites d L} (ha : z ∈ A) : 1/8 * realProb d X x ≤ localSum G X x A :=
    (mul_le_mul_of_nonneg_right ht hp).trans (Finset.single_le_sum
      (f := fun y => G.grid.χ y x ^ 2 * realProb d X x)
      (fun _ _ => mul_nonneg (sq_nonneg _) hp) ha)
  have hz' : z ∈ G.centers 0 := by rwa [base_corners]
  rcases in_some_class G s hz' with h|h|h|h
  · linarith only [bound h,h₂,h₃]
  · linarith only [bound h,h₁,h₃]
  · linarith only [bound h,h₁,h₂]
  · exact (hnv (Finset.mem_biUnion.mpr ⟨z,h,hx⟩)).elim

theorem split_total (hu : 0 < U) (hs : amp G U b c₅ s X ≠ 0)
    {h : ℕ} (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h) :
    (h:ℝ) ≤
      8 * ((∑ z ∈ F G s, n G X 0 z) + (∑ z ∈ mixed G s, n G X 0 z) +
        ∑ z ∈ occupied G s, n G X 0 z) + 2 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c₅ s X := by
  have hbound := Finset.sum_le_sum (s := Finset.univ) fun x _ => charge_disjoint_bound G s X x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib,localSum_total,localSum_total,localSum_total,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at hbound
  unfold realProb at hbound
  rw [real_hole_total (d := d) hh hX] at hbound
  exact hbound.trans (add_le_add le_rfl (void_total G hu hs (charge_allowed hh hX).1))

end FromZero
