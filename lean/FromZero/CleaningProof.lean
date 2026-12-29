-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CleaningScalar
public import FromZero.FamilyShift
public import FromZero.BondShift
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L h r : ℕ} [NeZero L] {s : Seeds (V d L)} {Z : Potential d L}
    {ψ : Vec d L} {κ K C₀ U μ ε : ℝ}

def totalCost (d : Dim) (C₀ : ℝ) :=
  ((Circuit.shortSupportCap d : ℝ)*C₀ + 1) + 34 * (d.toNat:ℝ)

lemma totalCost_ge (d : Dim) (hc : 0 < C₀) : 1 ≤ totalCost d C₀ := by
  unfold totalCost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem shift_bound (hs : s.bounded) (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀)
    (he : ε ∈ Set.Icc (0:ℝ) 1) (hz : Z.good U C₀ ε r)
    (hb : ∀ X, allowed (defects (d := d) X) → siteBound (d := d) s κ K r X)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    shift (d := d) s ψ (interactions Z U) ≤
      totalCost d C₀ * (K * avg (d := d) ψ (mainError (d := d) s κ)) +
      ε*exchangeJ U * (K * avg (d := d) ψ (tailError (d := d) s)) := by
  obtain ⟨f,g,hf,hg,hf',hg',h⟩ := average_site_bound hb hh hψ
  have h₁ := family_shift hs hu hr hc he hz ψ f g hf hg h
  have h₂ := bond_shift hs hu hr ψ f hf (fun Q hQ => by simpa using h Q hQ true)
  have hj : 0 ≤ exchangeJ U := div_nonneg (by norm_num) (by linarith only [hu])
  rw [interactions,shift_add]
  refine le_trans (add_le_add h₁ h₂) ?_
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left hf' (zero_le_one.trans (totalCost_ge d hc)))
    (mul_le_mul_of_nonneg_left hg' (mul_nonneg he.1 hj)))
  unfold totalCost
  ring

theorem cleaning_of_site (h : SiteLaw d) : CleaningLaw d := by
  intro r hr C₀ C₁ hc hc'
  obtain ⟨K,hk,hb⟩ := h r hr C₁ hc'
  have hh := totalCost_ge d hc
  refine ⟨K*(totalCost d C₀+1),mul_pos hk (by linarith only [hh]),?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (2*(2*d.toReal + K*(totalCost d C₀+1)))] with U hu hU
  intro L inst hL ε he Z hz μ hm s κ hs h' ht ψ hψ
  exact cleaning_from_shift hs.1 ht hψ Z hm.1 he hk hh hu hU
    (shift_bound hs.1 hu hr hc he hz (hb L hL s κ hs) ht hψ)

end FromZero.Clean
