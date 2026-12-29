-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalMove
public import ExactHubbard.Effective
public import WeakExchange.DyadicPathsWalk
public import HubbardCoexistence.Phys.Plaquette.Route
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Match
open WeakExchange.Paths

/-! ## Coordinate paths and Euclidean torus distance -/

/-- Each shortest cyclic coordinate displacement is bounded by the
Euclidean length of the displacement vector. -/
lemma torusNorm1D_le_torusDist {n L : ℕ} (v : Site n L) (j : Fin n) :
    (torusNorm1D (v j) : ℝ) ≤ HubbardFerro.torusDist v := by
  unfold HubbardFerro.torusDist
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum
    (f := fun i : Fin n => (torusNorm1D (v i) : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Comparison of the maximum coordinate distance used for the
coordinate paths with the Euclidean matching distance. -/
lemma torusMaxDist_le_distance (x y : V d L) :
    (torusMaxDist x y : ℝ) ≤ distance (d := d) x y := by
  let a : Fin d.toNat → ℕ := fun j => torusNorm1D ((x - y) j)
  have hne : (Finset.univ : Finset (Fin d.toNat)).Nonempty :=
    ⟨⟨0, by cases d <;> decide⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne a
  change ((Finset.univ.sup a : ℕ) : ℝ) ≤ HubbardFerro.torusDist (x - y)
  rw [hj]
  exact torusNorm1D_le_torusDist (x - y) j

/-- The canonical coordinate path has at most `d * distance x y`
nearest-neighbor bonds. -/
lemma torusPath_length_le_distance (x y : V d L) :
    ((walkBonds (torusPath x y)).length : ℝ) ≤
      (d.toNat : ℝ) * distance (d := d) x y := by
  calc
    _ ≤ (d.toNat : ℝ) * (torusMaxDist x y : ℝ) := by
      exact_mod_cast walkBonds_torusPath_length x y
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (torusMaxDist_le_distance (d := d) x y) (Nat.cast_nonneg _)

/-! ## Finite ℓ¹ bounds along graph walks -/

/-- A uniform bound on the sum of absolute differences across one
bond accumulates linearly in the number of bonds of a walk. -/
private lemma sum_abs_sub_le_walk {α ι : Type} [Fintype ι]
    (G : SimpleGraph α) (f : α → ι → ℝ) {B : ℝ}
    (h : ∀ u v, G.Adj u v → (∑ t : ι, |f u t - f v t|) ≤ B)
    {γ : List α} (hγ : γ ≠ [])
    (hadj : ∀ e ∈ walkBonds γ, G.Adj e.1 e.2) :
    (∑ t : ι, |f (γ.head hγ) t - f (γ.getLast hγ) t|) ≤
      ((walkBonds γ).length : ℝ) * B := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tail =>
      have huv : G.Adj u v := hadj (u, v) List.mem_cons_self
      have ht := ih (List.cons_ne_nil v tail)
        (fun e he => hadj e (List.mem_cons_of_mem _ he))
      let z := (v :: tail).getLast (List.cons_ne_nil v tail)
      have hlast : (u :: v :: tail).getLast hγ = z :=
        List.getLast_cons_cons
      simp only [List.head_cons] at ht ⊢
      rw [hlast]
      calc
        _ ≤ ∑ t : ι, (|f u t - f v t| + |f v t - f z t|) :=
          Finset.sum_le_sum fun t _ => abs_sub_le _ _ _
        _ ≤ B + ((walkBonds (v :: tail)).length : ℝ) * B := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (h u v huv) ht
        _ = _ := by
          rw [walkBonds_cons_cons, List.length_cons, Nat.cast_succ,
            add_mul, one_mul, add_comm]

/-- A finite family of functions with a uniform ℓ¹ bound across
each torus bond admits a bound in terms of the matching distance. -/
lemma sum_abs_sub_le_distance_mul_of_adj {ι : Type} [Fintype ι]
    (f : V d L → ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u v, (torusGraph d.toNat L).Adj u v →
      (∑ t : ι, |f u t - f v t|) ≤ B)
    (x y : V d L) :
    (∑ t : ι, |f x t - f y t|) ≤
      (d.toNat : ℝ) * distance (d := d) x y * B := by
  by_cases hxy : x = y
  · subst y
    rw [distance_self (d := d) x]
    simp
  have hL : 2 ≤ L := by
    by_contra hlt
    have h1 : L = 1 := by
      have := NeZero.pos L
      omega
    subst L
    exact hxy (Subsingleton.elim x y)
  have hw := sum_abs_sub_le_walk (torusGraph d.toNat L) f h
    (torusPath_ne_nil x y) (torusPath_adj hL x y)
  rw [torusPath_head, torusPath_getLast] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right
    (torusPath_length_le_distance (d := d) x y) hB)

/-! ## Section 8.1. Motion of a translated cutoff -/

/-- Across a fixed bond, every nonzero translated difference has
its first endpoint in the variation set. As the translation varies,
each possible first endpoint occurs exactly once. -/
lemma sum_abs_sub_translate_le_of_adj (g : V d L → ℝ) {Δ : ℝ}
    (hg : ∀ u v, (torusGraph d.toNat L).Adj u v → |g u - g v| ≤ Δ)
    {x y : V d L} (hxy : (torusGraph d.toNat L).Adj x y) :
    (∑ t : V d L, |g (x - t) - g (y - t)|) ≤
      Δ * (variationSet (d := d) g).card := by
  let S := variationSet (d := d) g
  calc
    _ ≤ ∑ t : V d L, if x - t ∈ S then Δ else 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hadj : (torusGraph d.toNat L).Adj (x - t) (y - t) := by
        simp only [sub_eq_add_neg]
        rw [add_comm x (-t), add_comm y (-t)]
        exact Plaquette.adj_add_left hxy
      by_cases ht : x - t ∈ S
      · rw [ite_eq_left ht]
        exact hg _ _ hadj
      · have he : g (y - t) = g (x - t) := by
          by_contra hne
          apply ht
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, y - t, hadj, hne⟩
        rw [ite_eq_right ht, he]
        simp
    _ = ∑ u : V d L, if u ∈ S then Δ else 0 :=
      Equiv.sum_comp (Equiv.subLeft x) (fun u => if u ∈ S then Δ else 0)
    _ = Δ * (S.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Section 8.1. The total absolute variation over all translations
of a cutoff is bounded by the matching distance times the bondwise
modulus and the size of the variation set. The estimate holds for
every real-valued profile on the torus. -/
theorem sum_abs_sub_translate_le (g : V d L → ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ)
    (hg : ∀ u v, (torusGraph d.toNat L).Adj u v → |g u - g v| ≤ Δ)
    (x y : V d L) :
    (∑ t : V d L, |g (x - t) - g (y - t)|) ≤
      (d.toNat : ℝ) * distance (d := d) x y * Δ *
        (variationSet (d := d) g).card := by
  rw [mul_assoc _ Δ]
  exact sum_abs_sub_le_distance_mul_of_adj (d := d)
    (fun (u t : V d L) => g (u - t))
    (B := Δ * (variationSet (d := d) g).card)
    (mul_nonneg hΔ (Nat.cast_nonneg _))
    (fun _ _ huv => sum_abs_sub_translate_le_of_adj (d := d) g hg huv)
    x y

end Match

end FromZero
