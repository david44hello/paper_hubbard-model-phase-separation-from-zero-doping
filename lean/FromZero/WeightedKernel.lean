-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.KernelMass
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

private def wkCoordWeight (k : ℕ) : ℝ :=
  (((k : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹

private lemma wk_coordWeight_nonneg (k : ℕ) :
    0 ≤ wkCoordWeight k := by
  unfold wkCoordWeight
  positivity

private lemma wk_weight_min_le (a b : ℕ) :
    wkCoordWeight (min a b) ≤ wkCoordWeight a + wkCoordWeight b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (wk_coordWeight_nonneg b)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (wk_coordWeight_nonneg a)

private lemma wk_one_dimensional_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      (∑ k ∈ Finset.range N, wkCoordWeight k) ≤ B := by
  have hs :
      Summable (fun k : ℕ => ((k : ℝ) ^ ((4 : ℝ) / 3))⁻¹) := by
    exact Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hinj : Function.Injective (fun k : ℕ => k + 1) := by
    intro a b hab
    change a + 1 = b + 1 at hab
    exact Nat.add_right_cancel hab
  have hw : Summable wkCoordWeight := by
    have hshift :
        Summable (fun k : ℕ =>
          (((k + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹) :=
      hs.comp_injective hinj
    apply hshift.congr
    intro k
    dsimp only [wkCoordWeight]
    rw [Nat.cast_add, Nat.cast_one]
  have ht : 0 ≤ ∑' k : ℕ, wkCoordWeight k :=
    tsum_nonneg wk_coordWeight_nonneg
  refine ⟨(∑' k : ℕ, wkCoordWeight k) + 1, by linarith, ?_⟩
  intro N
  have hN :
      (∑ k ∈ Finset.range N, wkCoordWeight k) ≤
        ∑' k : ℕ, wkCoordWeight k := by
    exact Summable.sum_le_tsum (Finset.range N)
      (fun k _ => wk_coordWeight_nonneg k) hw
  linarith

private lemma wk_sum_injective_le_range {α : Type*} [Fintype α]
    (g : α → ℕ) (hg : Function.Injective g)
    (N : ℕ) (hN : ∀ a, g a < N) :
    (∑ a : α, wkCoordWeight (g a)) ≤
      ∑ k ∈ Finset.range N, wkCoordWeight k := by
  calc
    (∑ a : α, wkCoordWeight (g a)) =
        ∑ k ∈ Finset.univ.image g, wkCoordWeight k := by
      symm
      apply Finset.sum_image
      intro a ha b hb hab
      exact hg hab
    _ ≤ ∑ k ∈ Finset.range N, wkCoordWeight k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (hN a)
      · intro k hk hnot
        exact wk_coordWeight_nonneg k

private lemma wk_torus_sum_bound {B : ℝ}
    (hB : ∀ N : ℕ, (∑ k ∈ Finset.range N, wkCoordWeight k) ≤ B)
    (L : ℕ) [NeZero L] :
    (∑ a : ZMod L, wkCoordWeight (torusNorm1D a)) ≤ 2 * B := by
  have hv : Function.Injective (fun a : ZMod L => a.val) := by
    intro a b hab
    have hc := congrArg (fun k : ℕ => (k : ZMod L)) hab
    simpa using hc
  have hnv : Function.Injective (fun a : ZMod L => L - a.val) := by
    intro a b hab
    apply hv
    change L - a.val = L - b.val at hab
    change a.val = b.val
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    omega
  have hval : (∑ a : ZMod L, wkCoordWeight a.val) ≤ B := by
    exact
      (wk_sum_injective_le_range (fun a : ZMod L => a.val) hv L
        (fun a => ZMod.val_lt a)).trans (hB L)
  have hnval : (∑ a : ZMod L, wkCoordWeight (L - a.val)) ≤ B := by
    exact
      (wk_sum_injective_le_range (fun a : ZMod L => L - a.val) hnv (L + 1)
        (fun a => by omega)).trans (hB (L + 1))
  calc
    (∑ a : ZMod L, wkCoordWeight (torusNorm1D a)) ≤
        ∑ a : ZMod L, (wkCoordWeight a.val + wkCoordWeight (L - a.val)) := by
      apply Finset.sum_le_sum
      intro a ha
      exact wk_weight_min_le a.val (L - a.val)
    _ = (∑ a : ZMod L, wkCoordWeight a.val) +
        ∑ a : ZMod L, wkCoordWeight (L - a.val) := by
      rw [Finset.sum_add_distrib]
    _ ≤ 2 * B := by
      linarith

private lemma wk_coord_le_dist {n L : ℕ} [NeZero L]
    (y : Site n L) (j : Fin n) :
    (torusNorm1D (y j) : ℝ) ≤ torusDist y := by
  change (torusNorm1D (y j) : ℝ) ≤
    Real.sqrt (∑ i : Fin n, (torusNorm1D (y i) : ℝ) ^ 2)
  have hle :
      (torusNorm1D (y j) : ℝ) ^ 2 ≤
        ∑ i : Fin n, (torusNorm1D (y i) : ℝ) ^ 2 := by
    exact Finset.single_le_sum
      (fun i _ => sq_nonneg (torusNorm1D (y i) : ℝ))
      (Finset.mem_univ j)
  have hsum :
      0 ≤ ∑ i : Fin n, (torusNorm1D (y i) : ℝ) ^ 2 := by
    exact Finset.sum_nonneg
      (fun i _ => sq_nonneg (torusNorm1D (y i) : ℝ))
  have hsqrt := Real.sq_sqrt hsum
  have hsqrt_nonneg :=
    Real.sqrt_nonneg (∑ i : Fin n, (torusNorm1D (y i) : ℝ) ^ 2)
  have hj_nonneg : 0 ≤ (torusNorm1D (y j) : ℝ) := by positivity
  nlinarith

private lemma wk_pointwise_bound {n L : ℕ} [NeZero L]
    (hn : n ≤ 3) (y : Site n L) :
    ((1 + torusDist y) ^ (n + 1))⁻¹ ≤
      ∏ j : Fin n, wkCoordWeight (torusNorm1D (y j)) := by
  have hd : 0 ≤ torusDist y := torusDist_nonneg y
  have hb : 0 < 1 + torusDist y := by
    linarith
  have hp :
      0 < ∏ j : Fin n,
        (((torusNorm1D (y j) : ℝ) + 1) ^ ((4 : ℝ) / 3)) := by
    apply Finset.prod_pos
    intro j hj
    exact Real.rpow_pos_of_pos (by positivity) _
  have hden :
      (∏ j : Fin n,
        (((torusNorm1D (y j) : ℝ) + 1) ^ ((4 : ℝ) / 3))) ≤
        (1 + torusDist y) ^ (n + 1) := by
    calc
      (∏ j : Fin n,
          (((torusNorm1D (y j) : ℝ) + 1) ^ ((4 : ℝ) / 3))) ≤
          ∏ _j : Fin n, (1 + torusDist y) ^ ((4 : ℝ) / 3) := by
        apply Finset.prod_le_prod₀
        · intro j hj
          positivity
        · intro j hj
          apply Real.rpow_le_rpow
          · positivity
          · have hjd := wk_coord_le_dist y j
            linarith
          · norm_num
      _ = ((1 + torusDist y) ^ ((4 : ℝ) / 3)) ^ n := by
        simp
      _ = (1 + torusDist y) ^ (((4 : ℝ) / 3) * (n : ℝ)) := by
        rw [Real.rpow_mul (le_of_lt hb), Real.rpow_natCast]
      _ ≤ (1 + torusDist y) ^ ((n + 1 : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le
        · linarith
        · have hnR : (n : ℝ) ≤ 3 := by
            exact_mod_cast hn
          simp only [Nat.cast_add, Nat.cast_one]
          linarith
      _ = (1 + torusDist y) ^ (n + 1) := by
        rw [Real.rpow_natCast]
  simpa only [one_div, wkCoordWeight, Finset.prod_inv_distrib] using
    (one_div_le_one_div_of_le hp hden)

private lemma wk_product_mass_bound {B : ℝ}
    (hB : ∀ N : ℕ, (∑ k ∈ Finset.range N, wkCoordWeight k) ≤ B)
    (n L : ℕ) [NeZero L] :
    (∑ y : Site n L,
      ∏ j : Fin n, wkCoordWeight (torusNorm1D (y j))) ≤ (2 * B) ^ n := by
  change
    (∑ y : Fin n → ZMod L,
      ∏ j : Fin n, wkCoordWeight (torusNorm1D (y j))) ≤ (2 * B) ^ n
  have hs :
      (∑ a : ZMod L, wkCoordWeight (torusNorm1D a)) ≤ 2 * B :=
    wk_torus_sum_bound hB L
  have hs0 :
      0 ≤ ∑ a : ZMod L, wkCoordWeight (torusNorm1D a) := by
    apply Finset.sum_nonneg
    intro a ha
    exact wk_coordWeight_nonneg _
  calc
    (∑ y : Fin n → ZMod L,
        ∏ j : Fin n, wkCoordWeight (torusNorm1D (y j))) =
        (∑ a : ZMod L, wkCoordWeight (torusNorm1D a)) ^ n := by
      simpa using
        (Fintype.prod_sum
          (fun (_j : Fin n) (a : ZMod L) =>
            wkCoordWeight (torusNorm1D a))).symm
    _ ≤ (2 * B) ^ n := pow_le_pow_left₀ hs0 hs n

private lemma wk_cancel_powers (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ((1 + r) ^ (3 * n + 3))⁻¹ * (1 + r) ^ (2 * n + 2) =
      ((1 + r) ^ (n + 1))⁻¹ := by
  have hp : 1 + r ≠ 0 := by
    linarith
  have he : 3 * n + 3 = (n + 1) + (2 * n + 2) := by
    omega
  rw [he, pow_add]
  field_simp [hp]

theorem weighted_kernel_mass (d : Dim) : ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, ∀ [NeZero L], ∀ x : V d L,
      (∑ y : V d L, kernel d.toNat (distance (d := d)) x y *
        (1+distance (d := d) x y)^(2*d.toNat+2)) ≤ C := by
  obtain ⟨B, hBpos, hB⟩ := wk_one_dimensional_bound
  refine ⟨(2 * B) ^ d.toNat, pow_pos (by positivity) _, ?_⟩
  intro L inst x
  have hn : d.toNat ≤ 3 := by
    cases d <;> decide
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
    (∑ y : V d L, kernel d.toNat (distance (d := d)) x y *
        (1 + distance (d := d) x y) ^ (2 * d.toNat + 2)) =
        ∑ y : V d L, ((1 + torusDist (x - y)) ^ (d.toNat + 1))⁻¹ := by
      apply Finset.sum_congr rfl
      intro y hy
      simpa only [kernel, distance] using
        wk_cancel_powers d.toNat (distance (d := d) x y)
          (distance_nonneg (d := d) x y)
    _ = ∑ y : V d L, ((1 + torusDist y) ^ (d.toNat + 1))⁻¹ := by
      apply Fintype.sum_equiv e
      intro y
      rfl
    _ ≤ ∑ y : V d L,
        ∏ j : Fin d.toNat, wkCoordWeight (torusNorm1D (y j)) := by
      apply Finset.sum_le_sum
      intro y hy
      exact wk_pointwise_bound hn y
    _ ≤ (2 * B) ^ d.toNat :=
      wk_product_mass_bound hB d.toNat L

end FromZero.Match
