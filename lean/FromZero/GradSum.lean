-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GeometricPart
public import WeakExchange.GridBuild
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}

/-- Summing the geometric fee separates the weighted profile mass
from the cardinality of the outer face layer. -/
lemma sum_gradFee_eq (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L)
    (p : V d L → ℝ) :
    (∑ y, gradFee r G j x p y) =
      (8*4^r : ℝ) * (8*(r:ℝ)/G.q)^2 * (∑ y, G.χsq j x y * p y) +
      8*(r:ℝ) * (8*(r:ℝ)/G.q)^4 *
        ((faceLayer d L G.q (G.sideAt j) x).card : ℝ) := by
  have hi (S : Finset (V d L)) :
      (∑ y, Match.ind (y ∈ S)) = (S.card : ℝ) := by
    calc
      _ = ∑ y ∈ S, Match.ind (y ∈ S) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun _ _ hy => by simp [Match.ind,hy])
      _ = ∑ _y ∈ S, (1 : ℝ) :=
        Finset.sum_congr rfl fun _ hy => by simp [Match.ind,hy]
      _ = _ := by simp
  dsimp only [gradFee]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hi]

/-- The geometric contribution to Proposition 5.3 and Lemma 5.2.
The quadratic face estimate is uniform in the block center. The
weighted profile term is rescaled exactly, allowing arbitrary real p. -/
theorem grad_sum (r : ℕ) (hj : j ≤ G.k) (_hx : x ∈ G.centers j)
    (hu : 0 < U) (p : V d L → ℝ) :
    polaronR d U ^ 2 * (∑ y, gradFee r G j x p y) ≤
      (8*4^r : ℝ)*(8*(r:ℝ))^2 / G.scale U 0 ^ 2 *
        (∑ y, G.χsq j x y * p y) +
      192*(r:ℝ)*(8*(r:ℝ))^4 / G.scale U 0 ^ 4 * G.scale U j ^ 2 := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hs : 0 < G.scale U 0 :=
    div_pos (Nat.cast_pos.mpr (side_pos G 0)) hR
  have hscale (i : ℕ) :
      G.scale U i * polaronR d U = (G.sideAt i : ℝ) :=
    div_mul_cancel₀ _ hR.ne'
  have hq : G.scale U 0 * polaronR d U = (G.q : ℝ) := by
    rw [hscale,Layout.sideAt,G.base,one_mul]
  have hqb : G.q ∣ G.sideAt j := dvd_mul_left _ _
  have hF : ((faceLayer d L G.q (G.sideAt j) x).card : ℝ) ≤
      24 * (G.scale U j * polaronR d U)^2 := by
    rw [hscale]
    exact_mod_cast card_faceLayer_le_sq (d := d) hqb (level_dvd G hj) x
  have hc : 0 ≤ 8*(r:ℝ)*(8*(r:ℝ)/G.q)^4 := by positivity
  rw [sum_gradFee_eq,mul_add]
  apply add_le_add
  · apply le_of_eq
    rw [← hq]
    field_simp [hs.ne',hR.ne']
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hc)
      (sq_nonneg (polaronR d U))).trans_eq ?_
    rw [← hq]
    field_simp [hs.ne',hR.ne']
    ring

/-- At a block of scale ℓ the density bound controls the profile
mass. In both dimensions the quadratic face area is at most ℓ^d. -/
theorem grad_rhs_volume (r : ℕ) {s ℓ ρ n : ℝ}
    (hs : 1 ≤ s) (hl : s ≤ ℓ) (_hρ : 0 < ρ)
    (hn : n ≤ 4*ρ*ℓ^d.toNat) :
    (8*4^r : ℝ)*(8*(r:ℝ))^2 / s^2 * n +
      192*(r:ℝ)*(8*(r:ℝ))^4 / s^4 * ℓ^2 ≤
    ((8*4^r : ℝ)*(8*(r:ℝ))^2*4*ρ +
      192*(r:ℝ)*(8*(r:ℝ))^4) / s^2 * ℓ^d.toNat := by
  have hs₂ : 0 < s^2 := zero_lt_one.trans_le (one_le_pow₀ hs)
  have hs₄ : s^2 ≤ s^4 := pow_le_pow_right₀ hs (by norm_num)
  have hv : ℓ^2 ≤ ℓ^d.toNat :=
    pow_le_pow_right₀ (hs.trans hl) (WeakExchange.dim_two_le d)
  rw [add_div,add_mul]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
    ring
  · exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hs₂ hs₄)
      hv (sq_nonneg _) (by positivity)

/-- At level zero the two scales coincide, so the face term loses
exactly two powers of the base scale. -/
theorem grad_rhs_zero (r : ℕ) {s n : ℝ} (hn : n ≤ 1) :
    (8*4^r : ℝ)*(8*(r:ℝ))^2 / s^2 * n +
      192*(r:ℝ)*(8*(r:ℝ))^4 / s^4 * s^2 ≤
    ((8*4^r : ℝ)*(8*(r:ℝ))^2 +
      192*(r:ℝ)*(8*(r:ℝ))^4) / s^2 := by
  rw [add_div]
  apply add_le_add
  · exact mul_le_of_le_one_right (by positivity) hn
  · by_cases hs : s = 0
    · simp [hs]
    · apply le_of_eq
      field_simp [hs]

/-- The gradient sum under the block density hypothesis. -/
theorem grad_sum_volume (r : ℕ) (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (hu : 0 < U) (hs : 1 ≤ G.scale U 0) (hl : G.scale U 0 ≤ G.scale U j)
    {ρ : ℝ} (hρ : 0 < ρ) (p : V d L → ℝ)
    (hn : (∑ y, G.χsq j x y * p y) ≤ 4*ρ*G.scale U j ^ d.toNat) :
    polaronR d U ^ 2 * (∑ y, gradFee r G j x p y) ≤
      ((8*4^r : ℝ)*(8*(r:ℝ))^2*4*ρ +
        192*(r:ℝ)*(8*(r:ℝ))^4) / G.scale U 0 ^ 2 *
          G.scale U j ^ d.toNat :=
  (grad_sum r hj hx hu p).trans (grad_rhs_volume (d := d) r hs hl hρ hn)

/-- The gradient sum for a level-zero read with profile mass at most one. -/
theorem grad_sum_zero (r : ℕ) (hx : x ∈ G.centers 0)
    (hu : 0 < U) (p : V d L → ℝ)
    (hn : (∑ y, G.χsq 0 x y * p y) ≤ 1) :
    polaronR d U ^ 2 * (∑ y, gradFee r G 0 x p y) ≤
      ((8*4^r : ℝ)*(8*(r:ℝ))^2 +
        192*(r:ℝ)*(8*(r:ℝ))^4) / G.scale U 0 ^ 2 :=
  (grad_sum r (Nat.zero_le G.k) hx hu p).trans
    (grad_rhs_zero r (s := G.scale U 0) hn)

end FromZero.Record
