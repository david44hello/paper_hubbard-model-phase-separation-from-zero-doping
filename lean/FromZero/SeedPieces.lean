-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadProfiles
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

def slopeSq (U b c : ℝ) (i : ℕ) :=
  G.steep U b c i ^ 2 / G.scale U i ^ (2*d.toNat)

def seedLevel (U b c : ℝ) (t : G.Record) (X : Occupation d L) (i : ℕ) :=
  slopeSq G U b c i * profileMass G X i (nonfullSet G t i) +
    slopeSq G U b c i * G.noise U b c i ^ 2 * profileMass G X i (readSet G t i)

theorem seed_levels (U b c : ℝ) (t : G.Record) (X : Occupation d L) :
    seedNodeSum G U b c t (count (bare (d := d)) (defects (d := d) X)) =
      ∑ i : Fin (G.k+1), seedLevel G U b c t X i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [seedLevel,profileMass,profileMass,readSet,nonfullSet,Finset.sum_filter,Finset.sum_filter,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : G.tag t i a = t i a := by
    simp [Layout.tag,Nat.le_of_lt_succ i.isLt]
  unfold seedNodeWeight slopeSq nonfull Match.ind
  by_cases h : t i a = .none
  · simp [he,h]
  by_cases h' : t i a = .full <;> simp [he,h,h']
  ring

lemma slopeSq_nn (hu : 0 < U) (b c : ℝ) (i : ℕ) :
    0 ≤ slopeSq G U b c i :=
  div_nonneg (sq_nonneg _) (pow_nonneg (unit_volume_pos G hu i).le _)

lemma slope_eq (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (i : ℕ) :
    slopeSq G U b c i * G.scale U i =
      c * (1/2:ℝ)^(i+1) * Layout.gap b i * G.scale U 0 ^ 2 := by
  have hi := unit_volume_pos G hu i
  have hg : 0 < Layout.gap b i := by unfold Layout.gap; positivity
  have he : G.scale U i ^ (2*d.toNat) =
      G.scale U i ^ (2*d.toNat-1) * G.scale U i := by
    rw [← pow_succ, Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ 2*d.toNat)]
  rw [slopeSq,Layout.steep,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
    div_eq_iff (by positivity),he]
  ring

open ChainRate

lemma noise_le_loss (hu : 0 < U) (hs : 1 ≤ G.scale U 0) (b c : ℝ) (i : ℕ) :
    slopeSq G U b c i * G.noise U b c i ^ 2 ≤ levelLoss 1 G U b c i := by
  have h₁ := hs.trans (Record.base_scale_le_level G hu i)
  have h₂ := unit_volume_pos G hu i
  have he : G.scale U i ^ d.toNat ≤ G.scale U i ^ (2*d.toNat) :=
    pow_le_pow_right₀ h₁ (by omega)
  unfold levelLoss slopeSq
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [one_mul,one_mul]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) he).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (Real.sqrt_nonneg _)))

end FromZero.Contours
