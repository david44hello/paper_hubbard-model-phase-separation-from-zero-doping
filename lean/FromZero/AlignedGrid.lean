-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.OriginBound
public import FromZero.ScaleChoice
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels ScaleChoice
variable {d : Dim} {D₀ : Setup} {U b c₅ ν ε η β θ S C K ℓ : ℝ}
    {a : Rate} {M k Q : ℕ}

/-- The bounds selected at fixed U, before the accuracy and the scale. -/
structure ReadyAt (d : Dim) (D₀ : Setup) (a : Rate) (b c₅ S U C K : ℝ) (M : ℕ) : Prop where
  positive : 0 < U
  large : 1 ≤ polaronR d U
  slope : mZero d U ≤ kappaConst d + 1
  exists_rotation : available d D₀ U
  clean : CleaningAt d D₀ U K
  small : ProductGrid.SmallCost d D₀ a b c₅ S U C M
  excess : ∀ τ : ℝ, 0 < τ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ Z : Potential d L, Applies D₀ U Z →
    ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
    |grandCost Z U h ψ| ≤ τ * volume d U L →
      defectExcess Z U (mZero d U) ψ ≤ 2 * τ * torusSites d L

lemma aligned_from_grid (hU : ReadyAt d D₀ a b c₅ S U C K M)
    (hC : 0 < C) (hK : 0 < K) (hS : 2 ≤ S)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hbν : 8*b ≤ ν) (he : 0 < η)
    (ht : TestBand ν ε b β) (hθ : 0 < θ) (hℓ : 0 < ℓ)
    (h₁ : edgeCap d * (S+1) / ℓ * (rhoStarConst d + 2*doubleCap d D₀) ≤ goalCost d η β)
    (h₂ : 1536 * D₀.C / ℓ ≤ goalCost d η β)
    (h₃ : motionCap d * θ * doubleCap d D₀ ≤ goalCost d η β)
    (h₄ : K / (1+θ*ℓ) ≤ goalCost d η β / 8)
    (hG : ∀ L : ℕ, ∀ [NeZero L], 4 * Q ∣ L → ∃ G : Layout d L,
      rangeOf G M k U S ∧ Prescribed G ∧ G.sideAt G.k = Q ∧ G.scale U G.k = ℓ ∧
      0 ≤ errorAt a G U b c₅ ∧
      thinConstant d (S+1) * C * rhoStarConst d * (errorAt a G U b c₅ * ℓ ^ d.toNat) ≤
        goalCost d η β / 2) : Aligned d U ν ε ℓ η Q := by
  let δ := goalCost d η β
  have hδ : 0 < δ := goalCost_pos d he ht.positive
  have hw : 0 < S+1 := by linarith
  have hc := thinConstant_pos d hw
  let ξ := δ / 2 / (thinConstant d (S+1) * ℓ^d.toNat)
  have hξ : 0 < ξ := by unfold ξ; positivity
  obtain ⟨τ,hτ,hL⟩ := hU.small k ξ hξ
  let z := min τ (min 1 (δ/16))
  have hz : 0 < z := by unfold z; positivity
  have hz₁ : z ≤ τ := min_le_left _ _
  have hz₂ : z ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hz₃ : z ≤ δ/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z,hz,?_⟩
  filter_upwards [hL,hU.excess z hz] with L hL hEx
  intro inst hd
  obtain ⟨G,hg,hpr,hq,hl,hpos,herr⟩ := hG L hd
  obtain ⟨Z,ha⟩ := hU.exists_rotation L hg.1.1
  obtain ⟨Y,hy⟩ := ha.2.2.2
  have h4 := hg.1.1
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos _) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  let t := θ * (G.sideAt G.k:ℝ)
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have ht₁ : ℓ ≤ (G.sideAt G.k:ℝ) := by
    rw [← hl]
    exact div_le_self (Nat.cast_nonneg _) hU.large
  have ht₂ : K / (1+t) ≤ δ/8 :=
    (div_le_div_of_nonneg_left hK.le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht₁ hθ.le))).trans h₄
  have hf := few_pairs ha hU.large ht₀ hK.le hz₃ ht₂ hδ (hEx hev Z ha)
    (hU.clean L Z ha t ht₀)
  have hv := volume_pos d L hU.positive
  have hi : thinConstant d (S+1) * G.scale U G.k ^ d.toNat * ξ ≤ δ/2 := by
    rw [hl]
    exact (mul_div_cancel₀ (δ/2) (by positivity : thinConstant d (S+1)*ℓ^d.toNat ≠ 0)).le
  have hp : Paid G Z U b c₅ (S+1) z δ := by
    refine paid_bound hU.positive hb.1 hw hpos hi (by rwa [hl]) hC ?_
    intro h hh hband φ hφ hn he'
    exact (hL Z ha G hg hpr).2 h hh hband φ hφ hn
      (he'.trans (mul_le_mul_of_nonneg_right hz₁ hv.le))
  have hρ := Sec1.rhoStarConst_pos d
  have hD := doubleCap_pos d D₀
  have hx : 0 ≤ edgeCap d := by unfold edgeCap; positivity
  refine ⟨Z,Y,D₀.C,D₀.depth,hy,?_⟩
  intro h hh hd' ψ hψ hn hE
  rw [← hl,← hq]
  refine origin_bound G ha hy hpr hU.positive hU.large hU.slope hb hbν ht
    hg.1.2.2.2.1 hg.2.2.2.2 hθ.le he hz₂ ?_ (by rwa [hl]) h₃ hf hp hh hd' hψ hn hE
  rw [hl]
  refine le_trans ?_ h₁
  have hbase := hg.2.2.2.2
  gcongr

end FromZero
