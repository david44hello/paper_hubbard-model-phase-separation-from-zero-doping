-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.VoidPrice
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf
variable {G : Layout d L} {t : G.Record} {D₀ : Setup} {b c δ S η : ℝ} {M h : ℕ}

theorem surface_absorb (hu : 0 < U) (hs : 1 ≤ G.scale U 0) (hm : 20 ≤ G.M)
    (hq : Cheap G D₀ U δ) (hδ : 0 < δ) (hn : ‖ψ‖ = 1) (t : G.Record) :
    4 * surfaceRate d D₀.C₀ * regionVol (d := d) U (strip (voidCore G t) D₀.s₀) +
      referenceRate d D₀ * regionVol (d := d) U (strip (voidCore G t) (D₀.s₀+1)) ≤
      δ * area G U t ψ := by
  have h₀ := strip_average t hm hq.1 hu hs hn
  have hr := HubbardSurface.polaronR_pos d hu
  have h₁ : regionVol (d := d) U (strip (voidCore G t) D₀.s₀) ≤
      regionVol (d := d) U (strip (voidCore G t) (D₀.s₀+1)) :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (strip_mono _ _))) (pow_pos hr _).le
  have hp := avg_nonnegative ψ (f := P G U t) (fun _ => pay_nonnegative G hu t _ _)
  have hC := surface_pos d D₀.hc
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ 4 * surfaceRate d D₀.C₀)) le_rfl).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_left h₀ (widthPrice_pos d D₀).le).trans ?_
  rw [← mul_assoc,← mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right hq.2.1 hp).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp (one_le_pow₀ hs)) hδ.le)

theorem defects_absorb (hu : 0 < U) (hm : 20 ≤ G.M) (hq : Cheap G D₀ U δ)
    (u : Draw d G.q) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ) :
    defectFee U (pureState (d := d) ψ hn)
      (strip (Low.translated (voidCore G t) u) (D₀.s₀+1)) ≤
      δ * (pairs G U t ψ + path G U b c t ψ) := by
  have h₀ := defect_avg hu hh hψ hs (void_strip hm hq.1 u t)
  have hp := avg_nonnegative ψ (selected_nn (collar G t))
  have hj := avg_nonnegative ψ (J_nonnegative G hu b c t)
  rw [defectFee,count_sum,pure_avg]
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity :
    0 ≤ 12*(d.toNat:ℝ)*polaronR d U ^ 2)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hq.2.2.1 (mul_nonneg (sq_nonneg (polaronR d U)) hp)
  have h₂ := mul_le_mul_of_nonneg_right hq.2.2.2 (mul_nonneg (sq_nonneg (polaronR d U)) hj)
  unfold pairs path
  linarith only [h₁,h₂]

end FromZero.Patch
