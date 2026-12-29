-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProjectionPrice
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
variable {G : Layout d L} {t : G.Record} {D₀ : Setup} {b c δ S η m : ℝ} {M h : ℕ}
    {I : SetOfSites d L} {u : Draw d G.q} {n : ℕ} {P₀ : Recorded d L n}

lemma layer_vol (hu : 0 < U) (hg : standard G U)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M)
    (u : Draw d G.q) (hn : ‖ψ‖ = 1) :
    regionVol (d := d) U (I ∪ voidSide G t u)ᶜ ≤
      collarFactor d G.M (G.scale U 0) * area G U t ψ := by
  have hc : (I ∪ voidSide G t u)ᶜ ⊆ collar G t :=
    fun x hx => layer_collar hi hr hm hx (by simp)
  have hR := HubbardSurface.polaronR_pos d hu
  rw [regionVol,div_le_iff₀ (pow_pos hR _)]
  refine (Nat.cast_le.mpr (Finset.card_le_card hc)).trans
    ((collar_average hu hg.2.2.2.1 t hn).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (base_le_area hu hg t ψ) (collarFactor_nn _ _ _)) (pow_pos hR _).le

lemma pay_volume (hu : 0 < U) (hg : standard G U) (hq : affordable G D₀ U δ)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M)
    (u : Draw d G.q) (hn : ‖ψ‖ = 1) (b c : ℝ) :
    2 * (D₀.C/U) * regionVol (d := d) U (I ∪ voidSide G t u)ᶜ ≤ δ * area G U t ψ := by
  have hc : 0 < D₀.C := by linarith only [D₀.hu]
  exact (mul_le_mul_of_nonneg_left (layer_vol hu hg hi hr hm u hn)
    (by positivity : 0 ≤ 2 * (D₀.C/U))).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hq.2.1 (costs_nonneg G hu b c t ψ).1)

lemma pay_surface (hu : 0 < U) (hg : standard G U) (hδ : 0 < δ)
    (hq : affordable G D₀ U δ) (u : Draw d G.q) (hn : ‖ψ‖ = 1) (t : G.Record) :
    4 * surfaceRate d D₀.C₀ * regionVol (d := d) U (strip (voidSide G t u) D₀.s₀) ≤
    δ * area G U t ψ := by
  rw [regionVol,voidSide,Low.translated,strip_card]
  have hR := HubbardSurface.polaronR_pos d hu
  exact (le_add_of_nonneg_right (mul_nonneg (reference_pos d D₀).le
    (div_nonneg (Nat.cast_nonneg _) (pow_pos hR _).le))).trans
    (surface_absorb hu hg.2.2.2.1 hg.2.2.1 hq.1 hδ hn t)

/-- The projected exterior and the physical energy of the shifted dense
interior are bounded above by the actual exterior energy, with its exact
change of slope. The record can be fixed before the radius. -/
theorem project_exterior (hz : Applies D₀ U Z) (hu : 24 ≤ U) (hR : 1 ≤ polaronR d U)
    (hav : available d D₀ U) (hμ : 0 ≤ mZero d U)
    (hg : standard G U) (hq : affordable G D₀ U δ) (hδ : 0 < δ)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hrec : (filled (voidSide G t u) (pureState (d := d) ψ hn)).RecordedBy P₀)
    (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (m : ℝ) :
    box Z U m (filled (voidSide G t u) (pureState (d := d) ψ hn)) I +
      Restore.projectedEnergy P₀ U (exchangeDensity d.toNat) (mZero d U) (I ∪ voidSide G t u)ᶜ ≤
      energy Z U (mZero d U) (pureState (d := d) ψ hn) (voidSide G t u)ᶜ -
      (m-mZero d U) * expect (chargeOp (d := d) I) ψ +
      3*δ*area G U t ψ + 3*δ*(pairs G U t ψ + path G U b c t ψ) := by
  have hp : 0 < U := by linarith
  have hL : 3 ≤ L := (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) hz.2.1)
  let A := voidSide G t u
  have h₁ := fill_price hz.2.2.1 hp D₀.hc ((div_le_one hp).mpr hz.1) D₀.hs hL
    (void_gap hi hr u) (pureState (d := d) ψ hn) (mZero d U) m
  rw [pure_avg] at h₁
  have h₂ := project_layer hz.2.2.1 hu D₀.hc hμ hL hrec (gap_extended hi hr hm u)
    (reference_lower hp hav)
  have h₃ := pay_touch hp hR hg hδ hb ht hh hψ hn hs hq A
  have h₄ := pay_double (t := t) hh hψ hn hq A
  have h₅ := pay_volume hp hg hq hi hr hm u hn b c
  have h₆ := pay_surface hp hg hδ hq u hn t
  have h₇ := defects_absorb hp hg.2.2.1 hq.1 u hh hψ hn hs
  have h₈ := mul_nonneg hδ.le (costs_nonneg G hp b c t ψ).2.1
  dsimp only [A,voidSide] at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end FromZero.Patch
