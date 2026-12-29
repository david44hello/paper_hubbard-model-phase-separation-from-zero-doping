-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalMove
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

private def kmCoordWeight (k : ℕ) : ℝ :=
  (((k : ℝ) + 1) ^ 2)⁻¹

private lemma km_coordWeight_nonneg (k : ℕ) :
    0 ≤ kmCoordWeight k := by
  unfold kmCoordWeight
  positivity

private lemma km_coordWeight_step (k : ℕ) :
    kmCoordWeight k ≤ 2 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + 2) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h₁ : 0 < (k : ℝ) + 1 := by positivity
  have h₂ : 0 < (k : ℝ) + 2 := by positivity
  rw [kmCoordWeight, ← one_div]
  apply (div_le_iff₀ (pow_pos h₁ 2)).2
  have halg :
      (2 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + 2)) * ((k : ℝ) + 1) ^ 2 =
        2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    field_simp [ne_of_gt h₁, ne_of_gt h₂]
    ring
  rw [halg]
  apply (le_div_iff₀ h₂).2
  linarith

private lemma km_range_bound (N : ℕ) :
    (∑ k ∈ Finset.range N, kmCoordWeight k) ≤
      2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero =>
      norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hden : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
      rw [hden]
      linarith [km_coordWeight_step N]

private lemma km_range_le_two (N : ℕ) :
    (∑ k ∈ Finset.range N, kmCoordWeight k) ≤ 2 := by
  exact (km_range_bound N).trans (sub_le_self _ (by positivity))

private lemma km_weight_min_le (a b : ℕ) :
    kmCoordWeight (min a b) ≤ kmCoordWeight a + kmCoordWeight b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    linarith [km_coordWeight_nonneg b]
  · rw [min_eq_right h]
    linarith [km_coordWeight_nonneg a]

private lemma km_sum_injective_le_two {α : Type} [Fintype α]
    (g : α → ℕ) (hg : Function.Injective g)
    (N : ℕ) (hN : ∀ a, g a < N) :
    (∑ a : α, kmCoordWeight (g a)) ≤ 2 := by
  classical
  calc
    (∑ a : α, kmCoordWeight (g a)) =
        ∑ k ∈ Finset.univ.image g, kmCoordWeight k := by
      symm
      apply Finset.sum_image
      intro a ha b hb hab
      exact hg hab
    _ ≤ ∑ k ∈ Finset.range N, kmCoordWeight k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (hN a)
      · intro k hk hk'
        exact km_coordWeight_nonneg k
    _ ≤ 2 := km_range_le_two N

private lemma km_torus_sum_le_four (L : ℕ) [NeZero L] :
    (∑ a : ZMod L, kmCoordWeight (torusNorm1D a)) ≤ 4 := by
  have hlt : ∀ a : ZMod L, a.val < L := by
    intro a
    apply ZMod.val_lt
  have hinj : Function.Injective (fun a : ZMod L => a.val) := by
    intro a b hab
    apply ZMod.val_injective
    exact hab
  have hend : Function.Injective (fun a : ZMod L => L - a.val) := by
    intro a b hab
    apply hinj
    change a.val = b.val
    change L - a.val = L - b.val at hab
    have ha := hlt a
    have hb := hlt b
    omega
  have hleft : (∑ a : ZMod L, kmCoordWeight a.val) ≤ 2 :=
    km_sum_injective_le_two (fun a : ZMod L => a.val) hinj (L + 1)
      (by
        intro a
        have ha := hlt a
        omega)
  have hright : (∑ a : ZMod L, kmCoordWeight (L - a.val)) ≤ 2 :=
    km_sum_injective_le_two (fun a : ZMod L => L - a.val) hend (L + 1)
      (by
        intro a
        omega)
  calc
    (∑ a : ZMod L, kmCoordWeight (torusNorm1D a)) ≤
        ∑ a : ZMod L, (kmCoordWeight a.val + kmCoordWeight (L - a.val)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact km_weight_min_le a.val (L - a.val)
    _ = (∑ a : ZMod L, kmCoordWeight a.val) +
        ∑ a : ZMod L, kmCoordWeight (L - a.val) := by
      rw [Finset.sum_add_distrib]
    _ ≤ 4 := by linarith

private lemma km_coord_le_dist {n L : ℕ} [NeZero L]
    (y : Site n L) (j : Fin n) :
    (torusNorm1D (y j) : ℝ) ≤ torusDist y := by
  calc
    (torusNorm1D (y j) : ℝ) =
        Real.sqrt ((torusNorm1D (y j) : ℝ) ^ 2) :=
      (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt (∑ i : Fin n, (torusNorm1D (y i) : ℝ) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum
        (fun i hi => sq_nonneg (torusNorm1D (y i) : ℝ))
        (Finset.mem_univ j)
    _ = torusDist y := rfl

private lemma km_pointwise_bound {n L : ℕ} [NeZero L] (y : Site n L) :
    ((1 + torusDist y) ^ (3 * n + 3))⁻¹ ≤
      ∏ j : Fin n, kmCoordWeight (torusNorm1D (y j)) := by
  have hR : 1 ≤ 1 + torusDist y := by
    linarith [torusDist_nonneg y]
  have hprod :
      (∏ j : Fin n, ((torusNorm1D (y j) : ℝ) + 1) ^ 2) ≤
        (1 + torusDist y) ^ (3 * n + 3) := by
    calc
      (∏ j : Fin n, ((torusNorm1D (y j) : ℝ) + 1) ^ 2) ≤
          ∏ _j : Fin n, (1 + torusDist y) ^ 2 := by
        apply Finset.prod_le_prod₀
        · intro j hj
          positivity
        · intro j hj
          exact pow_le_pow_left₀ (by positivity)
            (by linarith [km_coord_le_dist y j]) 2
      _ = (1 + torusDist y) ^ (2 * n) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ (1 + torusDist y) ^ (3 * n + 3) :=
        pow_le_pow_right₀ hR (by omega)
  have hpos :
      0 < ∏ j : Fin n, ((torusNorm1D (y j) : ℝ) + 1) ^ 2 := by
    apply Finset.prod_pos
    intro j hj
    positivity
  simpa only [one_div, kmCoordWeight, Finset.prod_inv_distrib] using
    (one_div_le_one_div_of_le hpos hprod)

private lemma km_product_mass_bound (n L : ℕ) [NeZero L] :
    (∑ y : Site n L, ∏ j : Fin n, kmCoordWeight (torusNorm1D (y j))) ≤
      (4 : ℝ) ^ n := by
  have hs : 0 ≤ ∑ a : ZMod L, kmCoordWeight (torusNorm1D a) :=
    Finset.sum_nonneg (fun a ha => km_coordWeight_nonneg _)
  calc
    (∑ y : Site n L, ∏ j : Fin n, kmCoordWeight (torusNorm1D (y j))) =
        (∑ a : ZMod L, kmCoordWeight (torusNorm1D a)) ^ n := by
      change
        (∑ y : Fin n → ZMod L, ∏ j : Fin n,
          kmCoordWeight (torusNorm1D (y j))) = _
      calc
        (∑ y : Fin n → ZMod L, ∏ j : Fin n,
            kmCoordWeight (torusNorm1D (y j))) =
            ∏ _j : Fin n, ∑ a : ZMod L,
              kmCoordWeight (torusNorm1D a) :=
          (Fintype.prod_sum
            (fun (_j : Fin n) (a : ZMod L) =>
              kmCoordWeight (torusNorm1D a))).symm
        _ = (∑ a : ZMod L, kmCoordWeight (torusNorm1D a)) ^ n := by
          simp
    _ ≤ (4 : ℝ) ^ n :=
      pow_le_pow_left₀ hs (km_torus_sum_le_four L) n

/-- Uniform bound independent of the side length. -/
theorem kernel_mass (d : Dim) : ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, ∀ [NeZero L], ∀ x : V d L,
      (∑ y : V d L, kernel d.toNat (distance (d := d)) x y) ≤ C := by
  refine ⟨(4 : ℝ) ^ d.toNat, by positivity, ?_⟩
  intro L inst x
  let e : V d L ≃ V d L :=
    { toFun := fun y => x - y
      invFun := fun y => x - y
      left_inv := by
        intro y
        funext j
        change x j - (x j - y j) = y j
        ring
      right_inv := by
        intro y
        funext j
        change x j - (x j - y j) = y j
        ring }
  calc
    (∑ y : V d L, kernel d.toNat (distance (d := d)) x y) =
        ∑ y : V d L,
          ((1 + torusDist (x - y)) ^ (3 * d.toNat + 3))⁻¹ := by
      rfl
    _ = ∑ y : V d L,
        ((1 + torusDist y) ^ (3 * d.toNat + 3))⁻¹ := by
      exact e.sum_comp
        (fun y : V d L => ((1 + torusDist y) ^ (3 * d.toNat + 3))⁻¹)
    _ ≤ ∑ y : V d L,
        ∏ j : Fin d.toNat, kmCoordWeight (torusNorm1D (y j)) := by
      apply Finset.sum_le_sum
      intro y hy
      exact km_pointwise_bound y
    _ ≤ (4 : ℝ) ^ d.toNat := km_product_mass_bound d.toNat L

end FromZero.Match
