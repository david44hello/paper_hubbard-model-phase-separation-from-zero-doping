-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ChargeAllowance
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

/-- A pointwise estimate for the loss of the label amplitudes gives
an energy estimate for the entire read on a sector vector. -/
theorem pay_local (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀)
    (he : ε ∈ Set.Icc (0:ℝ) 1) (hz : Z.good U C₀ ε r)
    (hn : readNorm (d := d) j w) (t : Occupation d L → ℝ)
    (hb : ∀ X, allowed (defects (d := d) X) →
      pays (d := d) U ε C₀ r X (charge (d := d) j w X) (4 * t X))
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    (∑ m ∈ labels j, grandCost Z U h (weighted (d := d) (w m) ψ)) - grandCost Z U h ψ ≤
      multiplier r * avg (d := d) ψ t := by
  unfold pays at hb
  choose! a e ha h₀ hp hq using hb
  let f := fun X => ∑ y, a X y
  let g := fun X => ∑ y, e X y
  have hc' : priced (d := d) r j w f g :=
    fun X hX => ⟨a X,e X,ha X hX,h₀ X hX,le_rfl,le_rfl,hq X hX⟩
  refine (read_price hu hr hc he hz hn hc' hh hψ).trans ?_
  rw [← avg_times]
  apply avg_mono_on
  intro X hX
  have ht := hp X (charge_allowed hh (by_contra fun h => hX (hψ X h))).1
  have h₁ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (4:ℝ)^r)
  unfold priceBySite at h₁
  unfold duePrice multiplier f g
  linarith only [h₁]

lemma factor_covered (hu : 0 < U) (hg : Prescribed G) (h : profileControl r M K G)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (ha : allowed (defects (d := d) X)) (hs : readyAt G r U b c M S j)
    (hmain : pays (d := d) U ε C₀ r X
      (fun Y => (mainAngle G U b c j x X - mainAngle G U b c j x Y)^2)
      (responseWeight G U b c j x X * mainBill G U ε A B j x X))
    (hfine : j = 0 → pays (d := d) U ε C₀ r X
      (fun Y => (ramp (8*u G U X j x/b-1) - ramp (8*u G U Y j x/b-1))^2 +
        Real.cos (ramp (8*u G U X j x/b-1))^2 *
        (ramp (32*n G X j x-1) - ramp (32*n G Y j x-1))^2)
      (fineBill G U ε F j x X)) :
    pays (d := d) U ε C₀ r X (charge (d := d) j (weights G U b c j x) X)
      (4 * meanDebit G U b c ε A B F j x X) := by
  have h₁ (Q : SetOfSites d L) (hQ : Perturbation.Supported (d := d) r Q)
      (q : Bool) (Y : Occupation d L) (he : changes (d := d) Q q X Y) :=
    charge_angle hj hx U b c X Y (fun _ => sharp_split G U b c j hb
      ((scaled_split hu hg h hj hx ha hQ he).1.trans hs.2.2.2.1))
  unfold meanDebit
  by_cases hj₀ : j = 0
  · rw [ite_eq_left hj₀]
    refine ((hmain.add ((hfine hj₀).scale (sq_nonneg (Real.sin (mainAngle G U b c j x X))))).scale
      (by norm_num : (0:ℝ) ≤ 4)).weaken le_rfl ?_
    intro Q hQ q Y he
    simpa only [ite_eq_left hj₀,mainAngle] using h₁ Q hQ q Y he
  rw [ite_eq_right hj₀,add_zero]
  refine (hmain.scale (by norm_num : (0:ℝ) ≤ 4)).weaken le_rfl ?_
  intro Q hQ q Y he
  simpa only [ite_eq_right hj₀,add_zero,mainAngle] using h₁ Q hQ q Y he

end FromZero.Record
