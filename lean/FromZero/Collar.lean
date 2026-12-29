-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PairGain
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

def fringe (G : Layout d L) (t : G.Record) := thick G (contour G t) (G.M+2)

def collar (G : Layout d L) (t : G.Record) :=
  (fringe G t).biUnion (cube G.q)

def collarFactor (d : Dim) (M : ℕ) (s : ℝ) :=
  thickFactor d * ((M:ℝ)+2)^d.toNat * (s^d.toNat)^2

lemma collarFactor_nn (d : Dim) (M : ℕ) (s : ℝ) : 0 ≤ collarFactor d M s := by
  unfold collarFactor thickFactor
  positivity

lemma collarFactor_mono (d : Dim) (M : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') :
    collarFactor d M s ≤ collarFactor d M s' := by
  unfold collarFactor thickFactor
  gcongr

lemma q_scale (G : Layout d L) (hu : 0 < U) :
    (G.q:ℝ) = G.scale U 0 * polaronR d U := by
  rw [Layout.scale,Layout.sideAt,G.base,one_mul,
    div_mul_cancel₀ _ (HubbardSurface.polaronR_pos d hu).ne']

theorem collar_size (hu : 0 < U) (hs : 1 ≤ G.scale U 0) (t : G.Record)
    (X : Occupation d L) :
    ((collar G t).card:ℝ) ≤
      collarFactor d G.M (G.scale U 0) * polaronR d U ^ d.toNat * P G U t X := by
  have hc : (collar G t).card ≤ (fringe G t).card * G.q ^ d.toNat := by
    unfold collar
    refine Finset.card_biUnion_le.trans ?_
    simp only [Whitney.cube_card (d := d) (Nat.le_of_dvd (NeZero.pos L) G.grid.divides),
      Finset.sum_const,smul_eq_mul,le_refl]
  have hf := (contour_volume G hu hs t X (G.M+2) (by omega)).2
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,q_scale G hu,mul_pow]
  refine (mul_le_mul_of_nonneg_right hf (mul_nonneg
    (pow_nonneg (unit_volume_pos G hu 0).le _) (pow_nonneg (HubbardSurface.polaronR_pos d hu).le _))).trans_eq ?_
  unfold collarFactor
  push_cast
  ring

theorem collar_average (hu : 0 < U) (hs : 1 ≤ G.scale U 0) (t : G.Record) (hn : ‖ψ‖ = 1) :
    ((collar G t).card:ℝ) ≤ collarFactor d G.M (G.scale U 0) *
      polaronR d U ^ d.toNat * avg (d := d) ψ (P G U t) := by
  rw [← avg_times]
  exact (avg_constant hn _).symm.le.trans (avg_mono_on fun X _ => collar_size hu hs t X)

end FromZero.Leaf
