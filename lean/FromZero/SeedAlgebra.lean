-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ZoneGrowth
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

theorem seed_algebra {D : ℕ} {s p j u R C A B K : ℝ}
    (hs : 1 ≤ s) (hp : 0 ≤ p) (hj : 0 ≤ j) (hu : 1 ≤ u) (hR : 1 ≤ R)
    (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hb : B ≤ C*(s^D)^2*p + 2*s^(D+2)*j)
    (hk : K ≤ 2*(B + A*p*s^D)) (hd : 1 ≤ D) :
    K / s^(D+2) ≤ (2*C+2*A+4) * (s^(D-1)*p + R^2*u*j) := by
  have hs₀ := zero_lt_one.trans_le hs
  have h₁ : s^D ≤ (s^D)^2 := le_self_pow₀ (one_le_pow₀ hs) (by decide)
  have h₂ : (s^D)^2 ≤ s^(D-1) * s^(D+2) := by
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hs (by omega)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hc) hp
  have h₄ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (mul_nonneg ha hp)
  have h₅ : j ≤ R^2 * u * j := le_mul_of_one_le_left hj
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hu)
  have hv := mul_le_mul_of_nonneg_left h₅ (pow_nonneg hs₀.le (D+2))
  have h₆ : 0 ≤ (2*C+2*A) * (R^2*u*j) * s^(D+2) := by positivity
  have h₇ : 0 ≤ s^(D-1)*p*s^(D+2) := by positivity
  rw [div_le_iff₀ (by positivity)]
  linarith only [hk,hb,h₃,h₄,hv,h₆,h₇]

end FromZero.Contours
