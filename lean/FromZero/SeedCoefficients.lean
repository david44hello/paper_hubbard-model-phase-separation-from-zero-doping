-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SparseTotal
public import FromZero.SeedAlgebra
public import FromZero.SeedSum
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

def fullFactor (d : Dim) := waveFactor d * 3 * rhoStarConst d
def baseFactor (d : Dim) := 2*countFactor d + 2*fullFactor d + 4
def nodeFactor (d : Dim) (s : ℝ) :=
  (s^2 + 1) * overlapFactor d * baseFactor d * s^(d.toNat+2)

lemma fullFactor_pos (d : Dim) : 0 < fullFactor d := by
  have h := waveFactor_pos d
  have h' := Sec1.rhoStarConst_pos d
  unfold fullFactor
  positivity

lemma countFactor_pos (d : Dim) : 0 < countFactor d := by
  have h := Sec1.rhoStarConst_pos d
  unfold countFactor
  positivity

lemma baseFactor_pos (d : Dim) : 0 < baseFactor d := by
  have h := fullFactor_pos d
  have h' := countFactor_pos d
  unfold baseFactor
  positivity

lemma nodeFactor_mono (d : Dim) : MonotoneOn (nodeFactor d) (Set.Ici 1) := by
  intro s hs s' _ h
  have hs₀ := zero_lt_one.trans_le (show 1 ≤ s from hs)
  have ht := hs₀.trans_le h
  have h₁ := overlap_pos d
  have h₂ := baseFactor_pos d
  unfold nodeFactor
  gcongr

def localAmount (U : ℝ) (t : G.Record) (X : Occupation d L) :=
  sparseMass G t X + waveFactor d * P G U t X * densityCap G U

lemma amount_bound (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : 1 ≤ G.scale U 0) (hX : amp G U b c t X ≠ 0)
    (ha : allowed (defects (d := d) X)) :
    2*localAmount G U t X / G.scale U 0 ^ (d.toNat+2) ≤
      baseFactor d * FromZero.penalty G U b c t X := by
  have hu' := zero_lt_one.trans_le hu
  have hp : 0 ≤ P G U t X := pay_nonnegative G hu' t X _
  have hj := J_nonnegative G hu' b c t X
  refine seed_algebra hs hp hj hu hr (countFactor_pos d).le (fullFactor_pos d).le
    (sparse_total G hu' hb hs hX ha) ?_ (by cases d <;> decide)
  unfold localAmount densityCap fullFactor
  exact le_of_eq (by ring)

theorem factor_bounds (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : 1 ≤ G.scale U 0) (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (ha : allowed (defects (d := d) X)) :
    count (bare (d := d)) (defects (d := d) X) (seedBaseProfile G t) /
      G.scale U 0 ^ (d.toNat+2) ≤ baseFactor d * FromZero.penalty G U b c t X ∧
    (G.scale U 0 ^ 2 + 1) * nodeBasis G U t X ≤
      nodeFactor d (G.scale U 0) * FromZero.penalty G U b c t X := by
  have hu' := zero_lt_one.trans_le hu
  have hs₀ := zero_lt_one.trans_le hs
  have h₁ := amount_bound G hu hr hb hs hX ha
  have h₂ := densityCap_pos G hu'
  have hp : 0 ≤ P G U t X := pay_nonnegative G hu' t X _
  have hw : (25:ℝ)^d.toNat ≤ waveFactor d :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (25:ℝ) ≤ 55) _).trans
      (le_add_of_nonneg_left (zone_pos d).le)
  constructor
  · refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) h₁
    refine (base_decay_mass G hu' hb ht hX).trans ?_
    unfold localAmount
    gcongr
  have h₃ := (div_le_iff₀ (by positivity)).mp h₁
  have h₄ : 0 ≤ localAmount G U t X := add_nonneg (sparseMass_nn G t X)
    (mul_nonneg (mul_nonneg (waveFactor_pos d).le hp) h₂.le)
  have h₅ := (le_mul_of_one_le_left h₄ (by norm_num : (1:ℝ) ≤ 2)).trans h₃
  have ho := overlap_pos d
  rw [nodeFactor,mul_assoc _ (_ ^ (d.toNat+2)),mul_assoc _ (baseFactor d),mul_assoc _ (overlapFactor d),
    mul_comm (_ ^ (d.toNat+2)) (FromZero.penalty _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by rw [← mul_assoc]; exact h₅) ho.le) (by positivity)

end FromZero.Contours
