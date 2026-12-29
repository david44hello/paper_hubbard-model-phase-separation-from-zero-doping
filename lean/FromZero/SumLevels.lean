-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TopRate
public import FromZero.LeadingLevel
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
variable {t : G.Record} {i : ℕ} {δ a : ℝ}
open ChainRate
variable {k R W : ℝ}

def effectsSmall (G : Layout d L) (U b c K δ : ℝ) :=
  ∀ i < G.k, levelLoss K G U b c i * G.scale U (i+1) ^ d.toNat ≤
    (δ / 3^d.toNat) * (1/2:ℝ)^(i+1)

theorem leading_sum (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (hA : 0 ≤ A)
    (hs : 1 ≤ G.scale U 0) (hk : 0 < k) (hsurf : surfaceControl G U b k t X)
    (hK : 0 ≤ K) (hdom : A ≤ K) (hδ : 0 < δ) (hsmall : A*c/k ≤ δ)
    (hd : effectsSmall G U b c K δ) :
    (∑ i : Fin (G.k+1), leadingPart G U b c A t X i) ≤
      2 * δ * surfaceCost G U t X +
      levelLoss K G U b c G.k * G.scale U G.k ^ d.toNat * (charged G U t X G.k).card := by
  have hp := (costs_nn hu G b c t X).1
  refine small_sum (f := leadingPart G U b c A t X) (by positivity) ?_
  intro i hi
  refine (leading_level hu hb hc hA hs hk hsurf hK hdom hi).trans ?_
  have h₀ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (1/2:ℝ)^(i+1))) hp
  rcases hi.eq_or_lt with he|hi
  · subst i
    rw [ite_eq_left rfl]
    refine add_le_add (h₀.trans ?_) le_rfl
    linarith only [mul_nonneg (mul_nonneg hδ.le hp) (show 0 ≤ (1/2:ℝ)^(G.k+1) by positivity)]
  rw [ite_eq_right hi.ne,add_zero]
  have h₁ := noise_lower_level (δ := δ/3^d.toNat) hu hs hsurf hi hK
    (by positivity) (hd i hi)
  rw [div_mul_cancel₀ _ (by positivity : (3:ℝ)^d.toNat ≠ 0)] at h₁
  linarith only [h₀,h₁]

lemma absorb_debit {m p j s rate l t f z g c₄ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (_hc : 0 < c₄) (hp : 0 ≤ p) (hj : 0 ≤ j)
    (hr : 0 ≤ rate) (h₁ : m*δ*(3+c₄) ≤ c₄) (h₂ : m*δ ≤ 1/2)
    (h₃ : 2*m*t ≤ rate)
    (hl : l ≤ 2*δ*p + t) (hf : f ≤ δ*(p+j)) (hz : z ≤ δ*(j+s))
    (hs : s ≤ c₄*(p+j)+rate) (hg : g ≤ l+f+z) :
    m*g ≤ c₄*(p+j)+rate := by
  have he : g ≤ δ*(3+c₄)*(p+j) + t + δ*rate := by
    linarith only [hg,hl,hf,hz,mul_le_mul_of_nonneg_left hs hδ.le,mul_nonneg hδ.le hj]
  linarith only [mul_le_mul_of_nonneg_left he hm.le,
    mul_le_mul_of_nonneg_right h₁ (add_nonneg hp hj),
    mul_le_mul_of_nonneg_right h₂ hr,h₃]

end FromZero.Record
