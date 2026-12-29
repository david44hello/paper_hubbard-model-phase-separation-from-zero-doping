-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadAmounts
public import FromZero.ReadUniform
public import FromZero.FineCount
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
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}
variable {t : G.Record} {i : ℕ} {δ a : ℝ}

def pathRatio (d : Dim) {L : ℕ} [NeZero L] (U b c ε : ℝ) (G : Layout d L) (t : G.Record) (X : Occupation d L) :=
  ((G.scale U 0 ^ 2)⁻¹ + ε * polaronR d U ^ (-d.toReal)) *
    count (bare (d := d)) (defects (d := d) X) (seed G U b c t)

def bulkCost (G : Layout d L) (U b c : ℝ) (t : G.Record) (X : Occupation d L) :=
  polaronR d U ^ 2 * U * Jcost G U b c t X

lemma costs_nn (hu : 0 < U) (G : Layout d L) (b c : ℝ) (t : G.Record) (X : Occupation d L) :
    0 ≤ surfaceCost G U t X ∧ 0 ≤ bulkCost G U b c t X := by
  have hp := unit_volume_pos G hu 0
  exact ⟨mul_nonneg (by positivity) (pay_nonnegative G hu t X _),
    mul_nonneg (by positivity) (J_nonnegative G hu b c t X)⟩

lemma finePart_le (hu : 0 < U) (hs : 1 ≤ G.scale U 0)
    (hx : amp G U b c t X ≠ 0) (ha : allowed (defects (d := d) X))
    (hF : 0 ≤ F) (_hδ : 0 < δ)
    (hs₁ : F * (2+80*3^d.toNat) ≤ δ * G.scale U 0)
    (hs₂ : F * 80 * G.scale U 0 ^ d.toNat ≤ δ * (polaronR d U ^ 2 * U)) :
    finePart G U F t X ≤ δ * (surfaceCost G U t X + bulkCost G U b c t X) := by
  have h₀ := unit_volume_pos G hu 0
  have hj := J_nonnegative G hu b c t X
  have hp : 0 ≤ Labels.P G U t X := pay_nonnegative G hu t X _
  have hs' := mul_le_mul_of_nonneg_left (fine_count hu hs hx ha)
    (show 0 ≤ F / G.scale U 0 ^ 2 by positivity)
  refine hs'.trans ?_
  rw [mul_add,mul_add δ]
  refine add_le_add ?_ ?_
  · unfold surfaceCost
    have he : G.scale U 0 ^ d.toNat = G.scale U 0 ^ (d.toNat-1) * G.scale U 0 := by
      rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (div_le_iff₀ h₀ |>.mpr hs₁) (mul_nonneg (pow_nonneg h₀.le (d.toNat-1)) hp))
    rw [he]
    field_simp
  · unfold bulkCost
    rw [← mul_assoc δ]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs₂ hj)
    rw [pow_add]
    field_simp

lemma seed_amount_nn (hu : 0 < U) (G : Layout d L) (b c : ℝ) (t : G.Record)
    (X : Occupation d L) :
    0 ≤ count (bare (d := d)) (defects (d := d) X) (seed G U b c t) :=
  count_nonnegative _ _ (bare_weight_nonnegative (d := d) _) _ (seed_nonnegative G hu b c t)

lemma pathPart_le (hu : 0 < U) (he : 0 ≤ ε) (_hB : 0 ≤ B) (_hF : 0 ≤ F)
    (hδ : 0 < δ) (h₁ : (B+F) * Real.sqrt U ≤ δ * U)
    (h₂ : (B+F) * polaronR d U ^ 2 * Real.sqrt U * (ε * exchangeJ U) ≤
      δ * (G.scale U 0 ^ 2)⁻¹) (t : G.Record) (X : Occupation d L) (b c : ℝ) :
    (B+F) * pathPart G U b c ε t X ≤
      δ * (bulkCost G U b c t X + pathRatio d U b c ε G t X) := by
  have hJ := J_nonnegative G hu b c t X
  have hN := seed_amount_nn hu G b c t X
  have hp := Real.rpow_pos_of_pos (HubbardSurface.polaronR_pos d hu) (-d.toReal)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg he hp.le)) hδ.le)
  unfold pathPart bulkCost pathRatio
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg (polaronR d U)) hJ),
    mul_le_mul_of_nonneg_right h₃ hN]

end FromZero.Record
