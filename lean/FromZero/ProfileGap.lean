-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Prescribed
public import FromZero.VariationSize
public import WeakExchange.HardCube
public import FixedU.HPad
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys

namespace ProfileGap
variable {d : Dim} {L q b : ℕ} [NeZero L]

/-- Removing the actual transition radius from each face leaves a cube
on which every factor of the product cutoff is one. -/
lemma blockCutoff_eq_one_of_mem_innerCube (hb : b ≤ L) {a x : V d L}
    (hx : x ∈ innerCube b (q / 4) a) :
    blockCutoff d L q b a x = 1 := by
  unfold blockCutoff
  refine Finset.prod_eq_one fun j _ => ?_
  let r := q / 4
  let u := x j - (a j + (r : ZMod L))
  have hu : u.val < b - 2 * r := (Finset.mem_filter.mp hx).2 j
  have hv : (x j - a j).val = u.val + r := by
    rw [show x j - a j = u + (r : ZMod L) by unfold u; abel,
      ZMod.val_add, ZMod.val_natCast_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hidx : rampIndex L b r (x j - a j) = 2 * r + 1 := by
    unfold rampIndex
    dsimp only
    rw [hv, ite_eq_right (show ¬ u.val + r < r by omega),
      ite_eq_left (show u.val + r < b - r by omega)]
  rw [blockCutoff1D, hidx, trigRamp_top, ite_self]

/-- Twice the volume removed by the two margins of width `q / 4`
is bounded by the dimension times the base side times the face area. -/
lemma twice_volume_gap_le (d : Dim) (b q : ℕ) :
    2 * ((b : ℝ) ^ d.toNat -
      ((b - 2 * (q / 4) : ℕ) : ℝ) ^ d.toNat) ≤
      (d.toNat : ℝ) * (q : ℝ) * (b : ℝ) ^ (d.toNat - 1) := by
  let m := b - 2 * (q / 4)
  have hmb : (m : ℝ) ≤ (b : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le _ _)
  have hwidth : 2 * ((b : ℝ) - (m : ℝ)) ≤ (q : ℝ) := by
    have hn : 2 * b ≤ q + 2 * m := by unfold m; omega
    have hr : 2 * (b : ℝ) ≤ (q : ℝ) + 2 * (m : ℝ) := by
      exact_mod_cast hn
    linarith only [hr]
  have hp := HPad.pow_sub_pow_le_dim d (Nat.cast_nonneg m) hmb
  calc
    _ ≤ 2 * ((d.toNat : ℝ) * ((b : ℝ) - (m : ℝ)) *
        (b : ℝ) ^ (d.toNat - 1)) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = (d.toNat : ℝ) * (2 * ((b : ℝ) - (m : ℝ))) *
        (b : ℝ) ^ (d.toNat - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg _)) (by positivity)

end ProfileGap

variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- The prescribed squared profile has the same mass as its hard cube. -/
lemma profile_mass (hg : Prescribed G)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    ∑ x : V d L, G.χsq i a x = (G.sideAt i : ℝ) ^ d.toNat := by
  have hqb : G.q ∣ G.sideAt i := dvd_mul_left _ _
  simp_rw [profile_eq G hg hi ha]
  exact blockCutoff_mass (d := d) hg.2.1 hqb (level_dvd G hi) ha

/-- Equal total masses identify the absolute discrepancy with twice
the mass deficit inside the hard cube. -/
theorem profile_gap_eq_deficit (hg : Prescribed G)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    (∑ x : V d L, |(if x ∈ cube (G.sideAt i) a then (1 : ℝ) else 0) -
      G.χsq i a x|) =
      2 * ((G.sideAt i : ℝ) ^ d.toNat -
        ∑ x ∈ cube (G.sideAt i) a, G.χsq i a x) := by
  have hqb : G.q ∣ G.sideAt i := dvd_mul_left _ _
  have hd := level_dvd G hi
  have hb := Nat.le_of_dvd (NeZero.pos L) hd
  have hpoint (x : V d L) :
      |(if x ∈ cube (G.sideAt i) a then (1 : ℝ) else 0) - G.χsq i a x| =
        (if x ∈ cube (G.sideAt i) a then 1 - 2 * G.χsq i a x else 0) +
          G.χsq i a x := by
    rw [profile_eq G hg hi ha x]
    by_cases hx : x ∈ cube (G.sideAt i) a
    · obtain ⟨hp,hl⟩ := blockCutoff_mem_Icc (d := d) hqb hd a x
      have hle : blockCutoff d L G.q (G.sideAt i) a x ^ 2 ≤ 1 :=
        pow_le_one₀ hp hl
      simp only [ite_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · simp only [ite_eq_right hx, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg (blockCutoff d L G.q (G.sideAt i) a x)),
        zero_add]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Whitney.cube_card (d := d) hb a,
    Nat.cast_pow, profile_mass G hg hi ha]
  ring

/-- The entire inner cube contributes its full cardinality to the
profile mass within the hard cube. -/
lemma profile_mass_inside (hg : Prescribed G)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    ((G.sideAt i - 2 * (G.q / 4) : ℕ) : ℝ) ^ d.toNat ≤
      ∑ x ∈ cube (G.sideAt i) a, G.χsq i a x := by
  have hb := Nat.le_of_dvd (NeZero.pos L) (level_dvd G hi)
  have hw : G.sideAt i - 2 * (G.q / 4) ≤ L :=
    (Nat.sub_le _ _).trans hb
  have hsub : innerCube (G.sideAt i) (G.q / 4) a ⊆
      cube (G.sideAt i) a := by
    intro x hx
    exact innerCube_margin (d := d) hb hx
      (by rw [Whitney.torusMaxDist_self]; simp)
  calc
    _ = ∑ _x ∈ innerCube (G.sideAt i) (G.q / 4) a, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, innerCube,
        Whitney.cube_card (d := d) hw, Nat.cast_pow]
    _ = ∑ x ∈ innerCube (G.sideAt i) (G.q / 4) a, G.χsq i a x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [profile_eq G hg hi ha x,
        ProfileGap.blockCutoff_eq_one_of_mem_innerCube
          (d := d) (q := G.q) hb hx, one_pow]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ?_
      rw [profile_eq G hg hi ha x]
      exact sq_nonneg _

/-- The exact integer transition radius gives a volume difference bound
at every level, including the sharp regime `G.q / 4 = 0`. -/
theorem profile_gap_le_volume (hg : Prescribed G)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    (∑ x : V d L, |(if x ∈ cube (G.sideAt i) a then (1 : ℝ) else 0) -
      G.χsq i a x|) ≤
      2 * ((G.sideAt i : ℝ) ^ d.toNat -
        ((G.sideAt i - 2 * (G.q / 4) : ℕ) : ℝ) ^ d.toNat) := by
  rw [profile_gap_eq_deficit G hg hi ha]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (profile_mass_inside G hg hi ha) _) (by norm_num)

/-- Section 8.1. The hard cube and prescribed squared profile differ
in total absolute mass by at most `d` times the base side times the
face area. No additional separation of scales is required. -/
theorem profile_gap (hg : Prescribed G)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    (∑ x : V d L, |(if x ∈ cube (G.sideAt i) a then (1 : ℝ) else 0) -
      G.χsq i a x|) ≤
      (d.toNat : ℝ) * (G.q : ℝ) * (G.sideAt i : ℝ) ^ (d.toNat - 1) :=
  (profile_gap_le_volume G hg hi ha).trans
    (ProfileGap.twice_volume_gap_le d (G.sideAt i) G.q)

/-- Uniform top-block estimate with explicit constant `C = 3`
in dimensions two and three. -/
theorem profile_gap_top (hg : Prescribed G)
    {a : V d L} (ha : a ∈ G.centers G.k) :
    (∑ x : V d L, |(if x ∈ cube (G.sideAt G.k) a then (1 : ℝ) else 0) -
      G.χsq G.k a x|) ≤
      3 * (G.q : ℝ) * (G.sideAt G.k : ℝ) ^ (d.toNat - 1) := by
  have hd : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  exact (profile_gap G hg le_rfl ha).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) (by positivity))

/-- The profile discrepancy and the number of sites incident to
changing bonds have a common surface estimate. -/
theorem profile_gap_add_variation_top (hg : Prescribed G)
    {a : V d L} (ha : a ∈ G.centers G.k) :
    (∑ x : V d L, |(if x ∈ cube (G.sideAt G.k) a then (1 : ℝ) else 0) -
      G.χsq G.k a x|) +
      ((variationSet (d := d) (G.χsq G.k a)).card : ℝ) ≤
      51 * (G.q : ℝ) * (G.sideAt G.k : ℝ) ^ (d.toNat - 1) := by
  refine (add_le_add (profile_gap_top G hg ha)
    (card_variationSet_top_real G hg ha)).trans_eq ?_
  ring

end FromZero
