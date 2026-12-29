-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ErrorBudget
public import FromZero.GridAverage
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match
variable {d : Dim} {L : ℕ} [NeZero L] {U τ t δ C θ : ℝ}
  {h : ℕ} {Z : Potential d L} {D₀ : Setup} {ψ : Vec d L}

def FewPairs (Z : Potential d L) (U τ t δ : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
    |grandCost Z U h ψ| ≤ τ * volume d U L → farMean d t ψ ≤ δ * volume d U L

lemma few_pairs (ha : Applies D₀ U Z) (hr : 1 ≤ polaronR d U) (ht : 0 ≤ t)
    (hc : 0 ≤ C) (hτ : τ ≤ δ/16) (hb : C/(1+t) ≤ δ/8) (hδ : 0 < δ)
    (he : ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
      |grandCost Z U h ψ| ≤ τ * volume d U L →
      defectExcess Z U (mZero d U) ψ ≤ 2 * τ * torusSites d L)
    (hcl : ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h,
      cleaning Z U (mZero d U) (D₀.C/U) 0 C (pairCut d L t) ψ) :
    FewPairs Z U τ t δ := by
  have hu := D₀.hu.trans ha.1
  have hp : 0 < U := by linarith
  have hε : D₀.C/U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [D₀.hu]) hp.le,(div_le_one hp).mpr ha.1⟩
  intro h hh ψ hψ hn hE
  have hf := few_far hu hc hε ht hh hψ hn (hcl h hh ψ hψ) (he h hh ψ hψ hn hE)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sites_by_U hp hr L) hδ.le)
  rw [← mul_div_assoc,le_div_iff₀ hp]
  have hi := mul_le_mul_of_nonneg_right (show 2*τ + C/(1+t) ≤ δ/4 by linarith only [hτ,hb])
    (Nat.cast_nonneg (α := ℝ) (torusSites d L))
  linarith only [hf,hi]

def CleaningAt (d : Dim) (D₀ : Setup) (U C : ℝ) :=
  ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L, Applies D₀ U Z →
    ∀ t : ℝ, 0 ≤ t → ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h,
      cleaning Z U (mZero d U) (D₀.C/U) 0 C (pairCut d L t) ψ

theorem cleaning_at (hc : CleaningLaw d) (hden : DensityLaw d) (D₀ : Setup) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, CleaningAt d D₀ U C := by
  let A := max 2 (kappaConst d + 1)
  have hA : 2 ≤ A := le_max_left _ _
  obtain ⟨C,hC,h⟩ := hc D₀.s₀ D₀.hs D₀.C₀ A D₀.hc (by linarith)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,slope_bounds hden,eventually_gt_atTop (0:ℝ)] with U hU hm hu
  intro L inst Z ha t ht
  have hε : D₀.C/U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [D₀.hu]) hu.le,(div_le_one hu).mpr ha.1⟩
  exact hU L ha.2.1 _ hε Z ha.2.2.1 _ ⟨hm.1.1,hm.1.2.trans (le_max_right _ _)⟩ _
    0 (pairCut_good_of_le ht _ hA ⟨le_rfl,zero_le_one⟩)

def Paid (G : Layout d L) (Z : Potential d L) (U b c₅ w τ δ : ℝ) :=
  ∀ h ≤ torusSites d L, (h:ℝ) ≤ upper d b * volume d U L →
    ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 → |grandCost Z U h ψ| ≤ τ * volume d U L →
    thinConstant d w * G.scale U G.k ^ d.toNat * leafMean G U b c₅ ψ ≤ δ * volume d U L

lemma paid_bound {G : Layout d L} {b c₅ w η a : ℝ}
    (hu : 0 < U) (hb : 0 < b) (hw : 0 < w) (ha : 0 ≤ a)
    (he : thinConstant d w * G.scale U G.k ^ d.toNat * η ≤ δ/2)
    (hs : thinConstant d w * C * rhoStarConst d * (a * G.scale U G.k ^ d.toNat) ≤ δ/2)
    (hC : 0 < C)
    (hpay : ∀ h ≤ torusSites d L, (h:ℝ) ≤ upper d b * volume d U L →
      ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 → |grandCost Z U h ψ| ≤ τ * volume d U L →
        leafMean G U b c₅ ψ ≤ C*a*h + η*volume d U L) :
    Paid G Z U b c₅ w τ δ := by
  intro h hh hh' ψ hψ hn hE
  have hp := volume_pos d L hu
  have hk := thinConstant_pos d hw
  have hl := unit_volume_pos G hu G.k
  have hρ := Sec1.rhoStarConst_pos d
  have h₀ : (h:ℝ) ≤ rhoStarConst d * volume d U L :=
    hh'.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hρ.le (by linarith)) hp.le)
  have hm := (hpay h hh hh' ψ hψ hn hE).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₀ (mul_nonneg hC.le ha)) le_rfl)
  refine (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ thinConstant d w * G.scale U G.k ^ d.toNat by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he hp.le,mul_le_mul_of_nonneg_right hs hp.le]

end FromZero
