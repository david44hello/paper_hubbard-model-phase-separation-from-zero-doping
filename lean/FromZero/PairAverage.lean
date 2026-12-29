-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PairMotion
public import FromZero.VariationSize
public import FromZero.FourAverage
public import FromZero.SpatialScale
public import FromZero.FarCost
public import FromZero.TranslateMatch
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L) {θ : ℝ}

lemma four_motion (g : V d L → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hg : ∀ x y, (torusGraph d.toNat L).Adj x y → |g x - g y| ≤ Δ)
    (x y : V d L) :
    (∑ t : V d L, |g (x - 4 • t) - g (y - 4 • t)|) ≤
      4^d.toNat * ((d.toNat:ℝ) * distance (d := d) x y * Δ *
        (variationSet (d := d) g).card) := by
  let f := fun z => |g z - g (y-x+z)|
  have he (z : V d L) : f (x-z) = |g (x-z) - g (y-z)| := by
    unfold f
    rw [show y-x+(x-z) = y-z by abel]
  have h := four_average (d := d) f (fun _ => abs_nonneg _) x
  rw [← Equiv.sum_comp (Equiv.subLeft x) f] at h
  change (∑ t, f (x-4 • t)) ≤ _ * ∑ t, f (x-t) at h
  simp_rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_abs_sub_translate_le g hΔ hg x y)
    (by positivity))

lemma top_partition (hg : Prescribed G) (x : V d L) :
    ∑ a ∈ G.centers G.k, G.χsq G.k a x = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun a ha => profile_eq G hg le_rfl ha x) ?_
  exact blockCutoff_partition hg.2.1 (dvd_mul_left _ _) (level_dvd G le_rfl) x

lemma two_charge (hg : Prescribed G) (x y : V d L) :
    (∑ a ∈ G.centers G.k, |G.χsq G.k a x - G.χsq G.k a y|) ≤ 2 := by
  have h (a) (ha : a ∈ G.centers G.k) :
      |G.χsq G.k a x - G.χsq G.k a y| ≤ G.χsq G.k a x + G.χsq G.k a y := by
    rw [abs_le]
    constructor <;> linarith only [(square_range G hg ha x).1,(square_range G hg ha y).1]
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_add_distrib,top_partition G hg,top_partition G hg]
  norm_num

lemma lattice_volume (G : Layout d L) :
    ((G.centers G.k).card:ℝ) * (G.sideAt G.k:ℝ)^d.toNat = torusSites d L := by
  rw [Layout.centers,card_corners d (level_dvd G le_rfl),Nat.cast_pow,← mul_pow,
    ← Nat.cast_mul,Nat.div_mul_cancel (level_dvd G le_rfl),torusSites,Nat.cast_pow]

def motionCap (d : Dim) := (4:ℝ)^d.toNat * d.toNat * 16 * 48

lemma motionCap_pos (d : Dim) : 0 < motionCap d := by
  have hd : 0 < d.toNat := by cases d <;> decide
  unfold motionCap
  positivity

lemma near_motion (hg : Prescribed G) {x y : V d L}
    (hxy : distance (d := d) x y ≤ θ * G.sideAt G.k) :
    (∑ t : V d L, ∑ a ∈ G.centers G.k,
      |G.χsq G.k a (x-4 • t) - G.χsq G.k a (y-4 • t)|) ≤
      motionCap d * θ * torusSites d L := by
  have hq : (0:ℝ) < G.q := Nat.cast_pos.mpr G.grid.positive
  have hh (a) (ha : a ∈ G.centers G.k) :=
    four_motion (d := d) _ (by positivity : (0:ℝ) ≤ 16/G.q) (square_gradient G hg ha) x y
  have hn := distance_nonneg (d := d) x y
  have h0 := hn.trans hxy
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hh).trans ?_
  let B := (G.sideAt G.k:ℝ)
  have he (a) (ha : a ∈ G.centers G.k) :
      4^d.toNat * ((d.toNat:ℝ) * distance (d := d) x y * (16/G.q) *
          (variationSet (d := d) (G.χsq G.k a)).card) ≤
        4^d.toNat * ((d.toNat:ℝ) * (θ * B) * (16/G.q) * (48*G.q*B^(d.toNat-1))) := by
    have hv := card_variationSet_top_real G hg ha
    unfold B
    gcongr
  refine (Finset.sum_le_sum he).trans_eq ?_
  have hb : B^d.toNat = B * B^(d.toNat-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by have := WeakExchange.dim_two_le d; omega)]
  rw [Finset.sum_const,nsmul_eq_mul,← lattice_volume G]
  unfold motionCap B at *
  rw [hb]
  field_simp

lemma pair_motion (hg : Prescribed G) (hθ : 0 ≤ θ) (x y : V d L) :
    (∑ t : V d L, ∑ a ∈ G.centers G.k,
      |G.χsq G.k a (x-4 • t) - G.χsq G.k a (y-4 • t)|) ≤
      motionCap d * θ * torusSites d L +
        (if θ*G.sideAt G.k ≤ distance (d := d) x y then 2*(torusSites d L:ℝ) else 0) := by
  split
  · refine le_trans (Finset.sum_le_sum (s := Finset.univ)
      fun t _ => two_charge G hg (x-4 • t) (y-4 • t)) ?_
    have h := motionCap_pos d
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      show Fintype.card (V d L) = torusSites d L from Phys.card_site d.toNat L,mul_comm]
    exact le_add_of_nonneg_left (by positivity)
  · rename_i hh
    rw [add_zero]
    exact near_motion G hg (not_le.mp hh).le

end FromZero
