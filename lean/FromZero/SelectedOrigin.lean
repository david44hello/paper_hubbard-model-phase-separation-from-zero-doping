-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SelectedCost
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Selected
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
  small : ∃ q : ℕ, Width d S U q ∧ SmallCost d D₀ a b c₅ S U C M q
  excess : ∀ τ : ℝ, 0 < τ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ Z : Potential d L, Applies D₀ U Z →
    ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
    |grandCost Z U h ψ| ≤ τ * volume d U L →
      defectExcess Z U (mZero d U) ψ ≤ 2 * τ * torusSites d L

lemma aligned_from_grid (hU : ReadyAt d D₀ a b c₅ S U C K M)
    {q : ℕ} (hsmall : SmallCost d D₀ a b c₅ S U C M q)
    (hC : 0 < C) (hK : 0 < K) (hS : 2 ≤ S)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hbν : 8*b ≤ ν) (he : 0 < η)
    (ht : TestBand ν ε b β) (hθ : 0 < θ) (hℓ : 0 < ℓ)
    (h₁ : edgeCap d * (S+1) / ℓ * (rhoStarConst d + 2*doubleCap d D₀) ≤ goalCost d η β)
    (h₂ : 1536 * D₀.C / ℓ ≤ goalCost d η β)
    (h₃ : motionCap d * θ * doubleCap d D₀ ≤ goalCost d η β)
    (h₄ : K / (1+θ*ℓ) ≤ goalCost d η β / 8)
    (hG : ∀ L : ℕ, ∀ [NeZero L], 4 * Q ∣ L → ∃ G : Layout d L,
      rangeOf G M k U S ∧ Prescribed G ∧ G.q = q ∧ G.sideAt G.k = Q ∧ G.scale U G.k = ℓ ∧
      0 ≤ errorAt a G U b c₅ ∧
      thinConstant d (S+1) * C * rhoStarConst d * (errorAt a G U b c₅ * ℓ ^ d.toNat) ≤
        goalCost d η β / 2) : Aligned d U ν ε ℓ η Q := by
  let δ := goalCost d η β
  have hδ : 0 < δ := goalCost_pos d he ht.positive
  have hw : 0 < S+1 := by linarith
  have hc := thinConstant_pos d hw
  let ξ := δ / 2 / (thinConstant d (S+1) * ℓ^d.toNat)
  have hξ : 0 < ξ := by unfold ξ; positivity
  obtain ⟨τ,hτ,hL⟩ := hsmall k ξ hξ
  let z := min τ (min 1 (δ/16))
  have hz : 0 < z := by unfold z; positivity
  have hz₁ : z ≤ τ := min_le_left _ _
  have hz₂ : z ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hz₃ : z ≤ δ/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z,hz,?_⟩
  filter_upwards [hL,hU.excess z hz] with L hL hEx
  intro inst hd
  obtain ⟨G,hg,hpr,hq',hq,hl,hpos,herr⟩ := hG L hd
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
    exact (hL Z ha G hg hpr hq').2 h hh hband φ hφ hn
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

theorem choose_aligned (hC : 0 < C) (hK : 0 < K)
    (hM : 20 ≤ M) (hS : 4*((M:ℝ)+4) ≤ S)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hbν : 8*b ≤ ν)
    (hν : 0 < ν) (hε : 0 < ε) (he : 0 < η)
    (hfast : UniformFast S (a b c₅)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ U, ReadyAt d D₀ a b c₅ S U C K M →
    ∀ t ≥ t₀, ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧
      ℓ * polaronR d U = q ∧ Aligned d U ν ε ℓ η q := by
  have hs : 2 ≤ S := by linarith only [hS,Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨β,ht⟩ := test_band_exists hν hε hb hbν
  have hδ := goalCost_pos d he ht.positive
  obtain ⟨θ,hθ,h₃,ℓ₀,h₀,hr⟩ := select_large_scales (K := K) d D₀ S hδ
  let B := thinConstant d (S+1) * C * rhoStarConst d
  have hB : 0 < B := mul_pos (mul_pos (thinConstant_pos d (by linarith)) hC)
    (Sec1.rhoStarConst_pos d)
  obtain ⟨t₀,ht₀,hchoice⟩ := uniform_choice_with_rate hs hfast 1 d.toNat
    (div_pos (half_pos hδ) hB)
  refine ⟨max t₀ ℓ₀,ht₀.trans_le (le_max_left _ _),?_⟩
  intro U hU t hT
  obtain ⟨q,⟨hq,hbase⟩,hsmall₀⟩ := hU.small
  obtain ⟨k,_,hk⟩ := hchoice t ((le_max_left _ _).trans hT)
  obtain ⟨m,hm,hℓ,hpos,hsmall⟩ := hk _ hbase
  let ℓ := widthAt ((q:ℝ)/polaronR d U) m k
  have hl : ℓ₀ ≤ ℓ := ((le_max_right _ _).trans hT).trans hℓ.1
  have heq : ℓ * polaronR d U = (m k*q:ℕ) := by
    unfold ℓ
    rw [widthAt,mul_assoc,
      div_mul_cancel₀ _ (HubbardSurface.polaronR_pos d hU.positive).ne',Nat.cast_mul]
  obtain ⟨h₁,h₂,h₄⟩ := hr ℓ hl
  refine ⟨ℓ,hℓ,m k*q,Nat.mul_pos (hm.positive k) hq,heq,
    aligned_from_grid (k := k) hU hsmall₀ hC hK hs hb hbν he ht hθ (h₀.trans_le hl) h₁ h₂ h₃ h₄ ?_⟩
  intro L inst hd
  obtain ⟨G,hg,hpr,hq',_,hside,hsc⟩ := hm.layout hM hS hbase hd
  have ht' : G.scale U G.k = ℓ := by rw [hg.2.2.1,hsc]
  have hb' : G.scale U 0 = (q:ℝ)/polaronR d U := by simp [hsc,widthAt,hm.base]
  have ha : errorAt a G U b c₅ = a b c₅ ((q:ℝ)/polaronR d U) k ℓ := by
    rw [errorAt,hb',ht',hg.2.2.1]
  refine ⟨G,hg,hpr,hq',hside,ht',?_,?_⟩
  · rwa [ha]
  · rw [ha]
    exact (le_div_iff₀' hB).mp hsmall

end FromZero.Selected
