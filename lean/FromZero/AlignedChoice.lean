-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.AlignedGrid
public import FromZero.CircuitProof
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

lemma select_large_scales (d : Dim) (D₀ : Setup) (S : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ motionCap d * θ * doubleCap d D₀ ≤ δ ∧
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ ≥ ℓ₀,
      edgeCap d * (S+1) / ℓ * (rhoStarConst d + 2*doubleCap d D₀) ≤ δ ∧
      1536 * D₀.C / ℓ ≤ δ ∧ K / (1+θ*ℓ) ≤ δ / 8 := by
  have hm := motionCap_pos d
  have hc := doubleCap_pos d D₀
  let θ := δ / (motionCap d * doubleCap d D₀)
  have hθ : 0 < θ := by unfold θ; positivity
  have h₃ : motionCap d * θ * doubleCap d D₀ ≤ δ := le_of_eq (by unfold θ; field_simp)
  let p := edgeCap d * (S+1) * (rhoStarConst d + 2*doubleCap d D₀)
  let ℓ₀ := max (max 1 (p/δ)) (max (1536*D₀.C/δ) (K / (δ/8) / θ))
  have h₀ : 0 < ℓ₀ := zero_lt_one.trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨θ,hθ,h₃,ℓ₀,h₀,?_⟩
  intro ℓ hl
  have hp := h₀.trans_le hl
  obtain ⟨⟨_,h₁⟩,h₂,h₄⟩ := (show (1 ≤ ℓ ∧ p/δ ≤ ℓ) ∧
      1536*D₀.C/δ ≤ ℓ ∧ K / (δ/8) / θ ≤ ℓ by
    simpa only [ℓ₀,max_le_iff] using hl)
  refine ⟨?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    exact (div_le_iff₀' hδ).mp h₁
  · exact (div_le_iff₀ hp).mpr ((div_le_iff₀' hδ).mp h₂)
  · exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' (by positivity : 0 < δ/8)).mp
      (((div_le_iff₀' hθ).mp h₄).trans (le_add_of_nonneg_left zero_le_one)))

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
  obtain ⟨q,hq,hbase⟩ := round_side hU.large (show 1 ≤ S by linarith)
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
    aligned_from_grid (k := k) hU hC hK hs hb hbν he ht hθ (h₀.trans_le hl) h₁ h₂ h₃ h₄ ?_⟩
  intro L inst hd
  obtain ⟨G,hg,hpr,_,_,hside,hsc⟩ := hm.layout hM hS hbase hd
  have ht' : G.scale U G.k = ℓ := by rw [hg.2.2.1,hsc]
  have hb' : G.scale U 0 = (q:ℝ)/polaronR d U := by simp [hsc,widthAt,hm.base]
  have ha : errorAt a G U b c₅ = a b c₅ ((q:ℝ)/polaronR d U) k ℓ := by
    rw [errorAt,hb',ht',hg.2.2.1]
  refine ⟨G,hg,hpr,hside,ht',?_,?_⟩
  · rwa [ha]
  · rw [ha]
    exact (le_div_iff₀' hB).mp hsmall

end FromZero
