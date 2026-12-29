-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadAmounts
public import FromZero.SeedMultiplier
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

/-- At every level of the layout the smoothed block counts sum to
the number of holes left after matching all double occupancies. -/
lemma n_sum_level (hi : i ≤ G.k) (ha : allowed (defects (d := d) X)) :
    (∑ y ∈ G.centers i, n G X i y) =
      (((Match.holes (defects (d := d) X)).card - (doubles (defects (d := d) X)).card : ℕ) : ℝ) := by
  let m := (Match.holes (defects (d := d) X)).card - (doubles (defects (d := d) X)).card
  have hc := charge_count (d := d) X
  unfold allowed at ha
  have hs : m ≤ torusSites d L ∧ X.card = torusSites d L - m := by
    unfold m
    omega
  change (∑ y ∈ G.centers i, n G X i y) = (m:ℝ)
  rw [← n_sum G hs.1 hs.2,base_corners,decompose_corners G _ hi]
  exact Finset.sum_congr rfl fun y _ => n_subdivision G i y

/-- Each charged block carries at least half its reference mass.
Summing over a level bounds the total charged volume for any record. -/
lemma charged_level (hu : 0 < U) (ha : allowed (defects (d := d) X))
    (hi : i ≤ G.k) (t : G.Record) :
    rhoStarConst d * G.scale U i ^ d.toNat * ((charged G U t X i).card:ℝ) ≤
      2 * (((Match.holes (defects (d := d) X)).card - (doubles (defects (d := d) X)).card : ℕ) : ℝ) := by
  have hp : 0 < rhoStarConst d * G.scale U i ^ d.toNat :=
    mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu i) _)
  rw [← n_sum_level (G := G) hi ha]
  calc
    _ = ∑ _y ∈ charged G U t X i, rhoStarConst d * G.scale U i ^ d.toNat := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ 2 * ∑ y ∈ G.centers i, n G X i y := by
      rw [charged,Finset.sum_filter,Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      split
      · rename_i hy
        have hv := hy.2
        rw [Labels.u,le_div_iff₀ hp] at hv
        linarith only [hv]
      · exact mul_nonneg (by norm_num) (n_nonnegative G X i y)

/-- Proposition 5.3. The total volume of charged top blocks is
controlled by the net charge, independently of the record. -/
theorem charged_top (hu : 0 < U) (ha : allowed (defects (d := d) X)) (t : G.Record) :
    rhoStarConst d * G.scale U G.k ^ d.toNat * ((charged G U t X G.k).card:ℝ) ≤
      2 * (((Match.holes (defects (d := d) X)).card - (doubles (defects (d := d) X)).card : ℕ) : ℝ) :=
  charged_level (G := G) (i := G.k) hu ha le_rfl t

/-- The charged top volume in the sector with h missing electrons. -/
theorem charged_top_sector (hu : 0 < U) (hh : h ≤ torusSites d L)
    (hx : X.card = torusSites d L - h) (t : G.Record) :
    G.scale U G.k ^ d.toNat * ((charged G U t X G.k).card:ℝ) ≤ 2 / rhoStarConst d * h := by
  obtain ⟨ha,he⟩ := charge_allowed (d := d) hh hx
  have ht := charged_top (G := G) hu ha t
  rw [he,Nat.add_sub_cancel_left,mul_assoc] at ht
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' (Sec1.rhoStarConst_pos d)).mpr ht

end FromZero.Record
