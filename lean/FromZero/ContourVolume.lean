-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourSetup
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


lemma thick_card (hu : 0 < U) (s : G.Record) (r : ℕ) (X : Occupation d L) :
    ((thick G (border G s ∪ occupied G s) r).card:ℝ) ≤ ((2*r+1:ℕ):ℝ)^d.toNat * (1 + G.scale U 0 ^ d.toNat) * P G U s X := by
  let A := border G s ∪ occupied G s
  have hsub : A ⊆ G.centers 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact border_sub G s h
    · exact ((in_cells G (s := s) (· = .low) x).mp h).1
  have he : thick G (border G s ∪ occupied G s) r ⊆ A.biUnion (neighborhood d G.q r) := by
    intro x hx
    obtain ⟨hc,y,hy,hxy⟩ := Finset.mem_filter.mp hx
    have hy' := hsub hy
    rw [base_corners] at hc hy'
    obtain ⟨k,hk,eq⟩ := near_offset (r := r) G.grid.positive G.grid.divides hc hy' hxy
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image.mpr
      ⟨k,Fintype.mem_piFinset.mpr (fun j => Finset.mem_Icc.mpr (hk j)),eq.symm⟩⟩
  have hnat := (Finset.card_le_card he).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => neighborhood_card z))
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at hnat
  have hcard : (A.card:ℝ) ≤ (border G s).card + ((occupied G s).card:ℝ) := by
    exact_mod_cast Finset.card_union_le (border G s) (occupied G s)
  have hoc := (div_le_iff₀ (pow_pos (unit_volume_pos G hu 0) d.toNat)).mp
    (price_components G hu s X).2
  have ha := hcard.trans (add_le_add (border_card G hu s X) hoc)
  refine (show ((thick G (border G s ∪ occupied G s) r).card:ℝ) ≤ ((2*r+1:ℕ):ℝ)^d.toNat * A.card by
    exact_mod_cast hnat).trans ?_
  refine (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ ((2*r+1:ℕ):ℝ)^d.toNat)).trans_eq ?_
  ring


def thickFactor (d : Dim) : ℝ := 2 * 3^d.toNat

lemma contour_volume (hu : 0 < U) (hs : 1 ≤ G.scale U 0)
    (t : G.Record) (X : Occupation d L) (r : ℕ) (hr : 1 ≤ r) :
    ((F G t ∩ thick G (N G t) r).card : ℝ) ≤
      thickFactor d * r ^ d.toNat * P G U t X ∧
    ((thick G (contour G t) r).card : ℝ) ≤
      thickFactor d * r ^ d.toNat * G.scale U 0 ^ d.toNat * P G U t X := by
  have hp : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have hc : ((2*r+1:ℕ):ℝ)^d.toNat ≤ 3^d.toNat * (r:ℝ)^d.toNat := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show 2*r+1 ≤ 3*r by omega)) _
  have he : contour G t = border G t ∪ occupied G t := by
    unfold contour border boundaryF
    rw [Finset.union_right_comm]
  unfold thickFactor
  constructor
  · refine (boundary_volume G hu t X r).trans (mul_le_mul_of_nonneg_right ?_ hp)
    rw [mul_assoc]
    exact hc.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [he]
  refine (thick_card G hu t r X).trans (mul_le_mul_of_nonneg_right ?_ hp)
  have hh : 1 + G.scale U 0 ^ d.toNat ≤ 2 * G.scale U 0 ^ d.toNat :=
    by rw [_root_.two_mul]; exact add_le_add (one_le_pow₀ hs) le_rfl
  exact (mul_le_mul hc hh (by positivity) (by positivity)).trans_eq (by ring)

end FromZero.Contours
