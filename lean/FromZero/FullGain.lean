-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafPressure
public import FromZero.DenseCharge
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

open WeakExchange.Absorb Whitney HubbardCoexistence.Phys
variable {I : SetOfSites d L} {r : ℕ} {y : V d L}

variable {h : ℕ} {m δ : ℝ} {ψ : Vec d L}

lemma dense_algebra {p ρ b m u v fee a q x : ℝ} (hm : 0 ≤ m)
    (hv : 0 ≤ v) (hp : 0 ≤ p) (hp' : p ≤ m*((1-8*b)*ρ))
    (hq : (1-2*b)*ρ*v ≤ q + x)
    (hu : u ≤ v + fee*a) :
    m*(8*b-2*b)*ρ*v ≤ -p*u + m*q + p*fee*a + m*x := by
  linarith only [mul_le_mul_of_nonneg_left hq hm,mul_le_mul_of_nonneg_left hu hp,
    mul_le_mul_of_nonneg_right hp' hv]

/-- Replace the supporting slope by the slope at zero on any full
region lying within two base widths of the prescribed cut. -/
lemma full_gain (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hder : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (hm : supportAt d U b m)
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hM : r+10 ≤ G.M) :
    gapCost d U b m * interiorVolume G U t ≤
      -pressure d U b m * regionVol (d := d) U I +
      (m-mZero d U) * expect (chargeOp (d := d) I) ψ +
      pressure d U b m * volumeFee G U * avg (d := d) ψ (P G U t) +
      (m-mZero d U) * (crossFactor d * avg (d := d) ψ (selected (collar G t))) := by
  obtain ⟨hp,hp',hm'⟩ := price_bounds hu hb hder hm
  exact dense_algebra (sub_nonneg.mpr hm') (volume_nonnegative G hu t) hp hp'
    (dense_charge hu hg hb ht hh hψ hn hs hi hr hM) (dense_volume hi hr hu hn)

theorem full_gain_small (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hder : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (hm : supportAt d U b m)
    (hprice : pressure d U b m * volumeFee G U ≤ δ)
    (hpair : (m-mZero d U) * crossFactor d ≤ δ * (polaronR d U ^ 2 * U))
    (hδ : 0 ≤ δ)
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hM : r+10 ≤ G.M) :
    gapCost d U b m * interiorVolume G U t ≤
      -pressure d U b m * regionVol (d := d) U I +
      (m-mZero d U) * expect (chargeOp (d := d) I) ψ +
      δ * area G U t ψ + δ * pairs G U t ψ := by
  refine (full_gain hu hg hb hder hm ht hh hψ hn hs hi hr hM).trans ?_
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · have hp := avg_nonnegative ψ (f := P G U t) (fun _ => pay_nonnegative G hu t _ _)
    exact (mul_le_mul_of_nonneg_right hprice hp).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hp (one_le_pow₀ hg.2.2.2.1)) hδ)
  rw [← mul_assoc,pairs,← mul_assoc δ]
  exact mul_le_mul_of_nonneg_right hpair (avg_nonnegative ψ (selected_nn _))

end FromZero.Leaf
