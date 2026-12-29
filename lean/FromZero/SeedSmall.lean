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

theorem seed_small (d : Dim) {C A δ : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hδ : 0 < δ) (B : ℝ → ℝ) (hB : MonotoneOn B (Set.Ici 1)) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
      1 ≤ U ∧ 1 ≤ polaronR d U ∧
      ∀ s ∈ Set.Icc S (S+1),
       ((s^2)⁻¹ + C/U * polaronR d U ^ (-d.toReal)) * A ≤ δ/2 ∧
       ((s^2)⁻¹ + C/U * polaronR d U ^ (-d.toReal)) ≤ 1 ∧
       (Real.sqrt U)⁻¹ * B s ≤ δ/2 := by
  let δ' := min (1/2:ℝ) (δ / (4*A))
  have hδ' : 0 < δ' := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1 / δ')] with S hS hS'
  filter_upwards [eventually_ge_atTop (1:ℝ),radius_large d,
    eventually_ge_atTop (C / δ'),eventually_ge_atTop ((B (S+1)/(δ/2))^2)] with U hu hr hc ht
  have hu₀ := zero_lt_one.trans_le hu
  have hr₀ := zero_lt_one.trans_le hr
  refine ⟨hu,hr,?_⟩
  intro s hs
  have hs₁ := hS.trans hs.1
  have hs₀ := zero_lt_one.trans_le hs₁
  have h₁ : (s^2)⁻¹ ≤ δ' := by
    rw [← one_div,div_le_iff₀' (by positivity)]
    exact (div_le_iff₀ hδ').mp
      ((hS'.trans hs.1).trans (le_self_pow₀ hs₁ (by decide)))
  have h₂ : C/U * polaronR d U ^ (-d.toReal) ≤ δ' := by
    rw [Real.rpow_neg hr₀.le,rpow_dim]
    refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (one_le_pow₀ hr))).trans ?_
    exact (div_le_iff₀' hu₀).mpr ((div_le_iff₀ hδ').mp hc)
  have h₃ : δ' * (4*A) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₄ : δ' ≤ 1/2 := min_le_left _ _
  refine ⟨?_,by linarith only [h₁,h₂,h₄],?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hA.le,h₃]
  rw [← div_eq_inv_mul,div_le_iff₀' (by positivity)]
  exact (hB hs₁ (hS.trans (by linarith)) hs.2).trans
    ((div_le_iff₀ (by positivity)).mp (Real.le_sqrt_of_sq_le ht))

end FromZero.Contours
