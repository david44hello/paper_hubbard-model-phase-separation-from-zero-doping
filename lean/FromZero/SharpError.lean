-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MarkedError
public import FromZero.ProfileGap
public import FromZero.MovingState
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match Translated
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

def edgeCap (d : Dim) := (4:ℝ)^d.toNat * 3

def profileLoss (a x : V d L) :=
  |(if x ∈ cube (G.sideAt G.k) a then (1:ℝ) else 0) - G.χsq G.k a x|

lemma profileLoss_sum (hg : Prescribed G) (x : V d L) :
    (∑ t : V d L, ∑ a ∈ G.centers G.k, profileLoss G a (x - 4 • t)) ≤
      edgeCap d * G.q / G.sideAt G.k * (torusSites d L:ℝ) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (side_pos G G.k)
  have hh (a) (ha : a ∈ G.centers G.k) := (four_average (d := d) (profileLoss G a)
    (fun _ => abs_nonneg _) x).trans
      (mul_le_mul_of_nonneg_left (profile_gap_top G hg ha) (by positivity))
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hh).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,← lattice_volume G,edgeCap,
    show (G.sideAt G.k:ℝ)^d.toNat =
      (G.sideAt G.k:ℝ)*(G.sideAt G.k:ℝ)^(d.toNat-1) by
        rw [← pow_succ',Nat.sub_add_cancel (by have := WeakExchange.dim_two_le d;omega)]]
  field_simp

lemma loss_on_set (hg : Prescribed G) (S : SetOfSites d L) :
    (∑ t : V d L, ∑ a ∈ G.centers G.k, ∑ x ∈ S, profileLoss G a (x - 4 • t)) ≤
      edgeCap d * G.q / G.sideAt G.k * (torusSites d L:ℝ) * S.card := by
  have h := Finset.sum_le_sum (s := S) fun x _ => profileLoss_sum G hg x
  rw [Finset.sum_comm,Finset.sum_const,nsmul_eq_mul,mul_comm] at h
  simp_rw [Finset.sum_comm (s := S) (t := G.centers G.k)] at h
  exact h

def sharpLoss (X : Occupation d L) (a : V d L) :=
  |missing (d := d) (cube (G.sideAt G.k) a) X - signedCount (d := d) (G.χsq G.k a) X|

lemma sharpLoss_point (X : Occupation d L) (a : V d L) :
    sharpLoss G X a ≤ (∑ x ∈ emptySites X, profileLoss G a x) +
      ∑ x ∈ doublons (d := d) X, profileLoss G a x := by
  rw [sharpLoss,sharp_signed,signedCount,signedCount,sub_sub_sub_comm,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact (abs_sub _ _).trans
    (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))

lemma sharpLoss_shift (X : Occupation d L) (a t : V d L) :
    sharpLoss G (occ (d := d) (-(4 • t)) X) a ≤
      (∑ x ∈ emptySites X, profileLoss G a (x-4 • t)) +
      ∑ x ∈ doublons (d := d) X, profileLoss G a (x-4 • t) := by
  refine (sharpLoss_point G _ _).trans_eq ?_
  have he := holes_shift (d := d) (-(4 • t)) X
  have hd := doubles_shift (d := d) (-(4 • t)) X
  simp only [extract_holes,extract_doubles] at he hd
  have hinj : Function.Injective ((-(4 • t))+·) := fun _ _ h => add_left_cancel h
  rw [he,hd,Finset.sum_image hinj.injOn,Finset.sum_image hinj.injOn]
  simp only [sub_eq_neg_add]

lemma sharpLoss_config (hg : Prescribed G) {X : Occupation d L} {h : ℕ}
    (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h) :
    (∑ t : V d L, ∑ a ∈ G.centers G.k, sharpLoss G (occ (d := d) (-(4 • t)) X) a) ≤
      edgeCap d * G.q / G.sideAt G.k * (torusSites d L:ℝ) *
        (h + 2*((doublons (d := d) X).card:ℝ)) := by
  have he := (charge_allowed (d := d) hh hX).2
  rw [extract_holes,extract_doubles] at he
  refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun a _ => sharpLoss_shift G X a t).trans ?_
  simp_rw [Finset.sum_add_distrib]
  refine (add_le_add (loss_on_set G hg _) (loss_on_set G hg _)).trans_eq ?_
  rw [he,Nat.cast_add]
  ring

def hardError (ψ : Vec d L) :=
  ∑ a ∈ G.centers G.k, countMean ψ (missing (d := d) (cube (G.sideAt G.k) a))
    (signedCount (d := d) (G.χsq G.k a))

theorem translated_hard_error (hg : Prescribed G) {h : ℕ} (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    {g : V d L → Occupation d L → ℝ} (hs : ∀ t, Spin.shiftSigns (d := d) (4 • t) (g t)) :
    (∑ t : V d L, hardError G (Spin.pull (Spin.shiftO (d := d) (4 • t)) (g t) ψ)) ≤
      edgeCap d * G.q / G.sideAt G.k * (torusSites d L:ℝ) *
        (h + 2 * expect (D d L) ψ) := by
  have he (φ : Vec d L) : hardError G φ =
      avg (d := d) φ (fun X => ∑ a ∈ G.centers G.k, sharpLoss G X a) := by
    unfold hardError countMean avg sharpLoss
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [he,pull_avg _ (hs _) ψ]
  have h1 : (∑ X, ‖ψ X‖^2) = 1 := by rw [← PiLp.norm_sq_eq_of_L2,hn,one_pow]
  unfold avg
  rw [Finset.sum_comm,double_mean]
  conv_rhs => rw [← one_mul (h:ℝ),← h1,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [← Finset.mul_sum]
  by_cases hX : X.card = torusSites d L - h
  · refine (mul_le_mul_of_nonneg_left (sharpLoss_config G hg hh hX)
      (sq_nonneg ‖ψ X‖)).trans_eq ?_
    ring
  · simp [hψ X hX]

end FromZero
