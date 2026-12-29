-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ScaledSeed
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

def DiagonalLimit (d : Dim) (B : ℝ) :=
  ∀ L : ℕ, ∀ [NeZero L], ∀ I : SetOfSites d L, ∀ f : V d L → ℝ,
    (∑ x, (surfaceSeeds I f).base x) ≤ B * I.card

lemma scaled_pair {B δ : ℝ} (hu : 0 < U) (he : 0 ≤ ε) (hk : 0 ≤ K)
    (hb : 0 ≤ B) (hB : DiagonalLimit d B)
    (hs : 1 ≤ G.scale U 0) (hn : ‖ψ‖ = 1)
    (hδ : 2 * K * ε * B * collarFactor d G.M (G.scale U 0) ≤ δ)
    (b c : ℝ) (t : G.Record) :
    polaronR d U ^ 2 * K * (2 * ε * exchangeJ U *
      (∑ z, (joint G U b c t).base z)) ≤ δ * area G U t ψ := by
  have hr := HubbardSurface.polaronR_pos d hu
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hsc : polaronR d U ^ 2 * exchangeJ U * polaronR d U ^ d.toNat = 1 := by
    rw [exchange_scale d hu,Real.rpow_neg hr.le,rpow_dim,inv_mul_cancel₀ (by positivity)]
  have ha := avg_nonnegative ψ (f := P G U t) (fun _ => pay_nonnegative G hu t _ _)
  have hdiag := (hB L (collar G t) (seed G U b c t)).trans
    (mul_le_mul_of_nonneg_left (collar_average hu hs t hn) hb)
  have hpos := collarFactor_nn d G.M (G.scale U 0)
  have hd : 0 ≤ δ := le_trans (by positivity) hδ
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiag
    (show 0 ≤ 2*ε*exchangeJ U by positivity))
    (show 0 ≤ polaronR d U ^ 2 * K by positivity)) ?_
  unfold area
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha (one_le_pow₀ hs)) hd)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hδ ha)
  conv_rhs => rw [← one_mul (2 * K * ε * B * _ * _),← hsc]
  exact le_of_eq (by ring)

end FromZero.Leaf
