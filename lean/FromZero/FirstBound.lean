-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DiagonalLimit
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

def firstBound (G : Layout d L) (Z : Potential d L) (U b c δ a η H : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ‖ψ‖ = 1 →
    (1/20:ℝ) * (pairs G U t ψ + path G U b c t ψ) ≤
      grandCost Z U h ψ + H*δ*area G U t ψ + H*a*h + η*volume d U L

lemma scaled_gain (hu : 0 < U) (he : 0 ≤ ε) (hK : 0 ≤ K)
    (hs : (joint G U b c t).bounded)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hc : cleaning Z U μ ε κ K (joint G U b c t) ψ) :
    (1/10:ℝ) * (pairs G U t ψ + path G U b c t ψ) ≤
      polaronR d U ^ 2 * defectExcess Z U μ ψ +
      K * (polaronR d U ^ 2 * (κ^2 + ε*exchangeJ U) *
        Clean.countMean (d := d) (joint G U b c t) ψ (seed G U b c t)) +
      polaronR d U ^ 2 * K * (2 * ε * exchangeJ U * (∑ z, (joint G U b c t).base z)) := by
  have h := mul_le_mul_of_nonneg_left (joint_cleaning hu he hK hs hh hψ hn hc)
    (sq_nonneg (polaronR d U))
  unfold pairs path joint
  linarith only [h]

lemma absorb_first {p j l a x v g δ K C : ℝ}
    (_hp : 0 ≤ p) (hj : 0 ≤ j) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (_hK : 0 ≤ K) (hδ : (K*C^2+1)*δ ≤ 1/20) (hd : 0 ≤ δ)
    (hn : 1/10*(l+j) ≤ g + v + K * (C^2 * (δ * (p+j) + a)) + δ*p)
    (hx : x = K*C^2+1) :
    1/20*(l+j) ≤ g + x*δ*p + x*a + v := by
  subst x
  linarith only [hn,hl,ha,mul_le_mul_of_nonneg_right hδ hj,mul_nonneg hd hj]

theorem first_bound {D : Setup} {B δ a η : ℝ} (hu : 0 < U) (he : 0 ≤ ε)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hB : DiagonalLimit d B) (hb : 0 ≤ B)
    (hd : 0 ≤ δ) (ha : 0 ≤ a) (hδ : (K*C^2+1)*δ ≤ 1/20)
    (hprice : Record.seedPrice G U b c ε δ a)
    (hz : Applies D U Z) (hf : ExcessBound d U η L) (hs : 1 ≤ G.scale U 0)
    (hdg : 2*K*ε*B*collarFactor d G.M (G.scale U 0) ≤ δ)
    (hgood : ∀ t : G.Record, (joint G U b c t).bounded)
    (hclean : ∀ h ≤ torusSites d L, ∀ t : G.Record, ∀ ψ ∈ sectorH d L h,
      cleaning Z U (mZero d U) ε (C/G.q) K (joint G U b c t) ψ) :
    firstBound G Z U b c δ a η (K*C^2 + 1) := by
  intro h hh t ht ψ hψ hsup hn
  have h₁ := scaled_gain hu he hK (hgood t) hh hψ hn (hclean h hh t ψ hψ)
  have h₂ := scaled_single hu he hC hprice ht hh hψ hn hsup
  have h₃ := scaled_pair hu he hK hb hB hs hn hdg b c t
  have h₄ := hf D Z hz h hh ψ hψ hn
  have h₅ := h₁.trans (add_le_add
    (add_le_add h₄ (mul_le_mul_of_nonneg_left h₂ hK)) h₃)
  obtain ⟨hp,hj,hl⟩ := costs_nonneg G hu b c t ψ
  rw [mul_assoc (K*C^2 + 1) a]
  exact absorb_first hp hj hl (mul_nonneg ha (Nat.cast_nonneg _)) hK hδ hd h₅ rfl

end FromZero.Leaf
