-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadLoss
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

/-- The squared chord length is bounded by the squared angle change. -/
private lemma angle_chord_sq (a a' : ℝ) :
    (Real.cos a - Real.cos a')^2 + (Real.sin a - Real.sin a')^2 ≤ (a-a')^2 := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := a-a')
  rw [Real.cos_sub] at hc
  linarith only [hc,Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq a']

/-- Split a varying amplitude into its two angular components. The
angular change is charged with the amplitude at the first endpoint. -/
private lemma angle_pair_sq (p q a a' : ℝ) :
    (p * Real.cos a - q * Real.cos a')^2 +
      (p * Real.sin a - q * Real.sin a')^2 ≤
    2 * (p-q)^2 + 2 * p^2 * (a-a')^2 := by
  have hs (s t : ℝ) :
      (p*s-q*t)^2 ≤ 2 * (p-q)^2 * t^2 + 2 * p^2 * (s-t)^2 := by
    linarith only [sq_nonneg ((p-q)*t - p*(s-t))]
  have hn : (p-q)^2 * (Real.sin a'^2 + Real.cos a'^2) = (p-q)^2 := by
    rw [Real.sin_sq_add_cos_sq,mul_one]
  linarith only [hs (Real.cos a) (Real.cos a'),hs (Real.sin a) (Real.sin a'),
    hn,mul_le_mul_of_nonneg_left (angle_chord_sq a a') (sq_nonneg p)]

/-- The four smooth components of a level-zero read. The two successive
splittings retain the squared amplitude reaching each angle at X. -/
private lemma fine_angle_sq (a a' f f' g g' : ℝ) :
    (Real.cos a - Real.cos a')^2 +
      ((Real.sin a * Real.cos f * Real.sin g -
        Real.sin a' * Real.cos f' * Real.sin g')^2 +
      ((Real.sin a * Real.cos f * Real.cos g -
        Real.sin a' * Real.cos f' * Real.cos g')^2 +
       (Real.sin a * Real.sin f - Real.sin a' * Real.sin f')^2)) ≤
    4 * ((a-a')^2 + Real.sin a^2 *
      ((f-f')^2 + Real.cos f^2 * (g-g')^2)) := by
  have ha := angle_chord_sq a a'
  have hf := angle_pair_sq (Real.sin a) (Real.sin a') f f'
  have hg := angle_pair_sq (Real.sin a * Real.cos f)
    (Real.sin a' * Real.cos f') g g'
  linarith only [ha,hf,hg,sq_nonneg (Real.cos a - Real.cos a'),
    sq_nonneg (Real.sin a * Real.sin f - Real.sin a' * Real.sin f'),
    sq_nonneg (Real.sin a * Real.cos f * (g-g'))]

/-- Separating the thin and high labels preserves the squared difference
when the cuts agree or either incoming amplitude vanishes. -/
private lemma sharp_angle_sq (v v' s t p q : ℝ)
    (hcut : (v < 3/2 ↔ v' < 3/2) ∨ s = 0 ∨ t = 0) :
    ((if v < 3/2 then s*p else 0) - (if v' < 3/2 then t*q else 0))^2 +
    ((if 3/2 ≤ v then s*p else 0) - (if 3/2 ≤ v' then t*q else 0))^2 =
      (s*p-t*q)^2 := by
  rcases hcut with h|h|h
  · rcases lt_or_ge v (3/2) with hv|hv
    · have hv' := h.mp hv
      simp [hv,hv',not_le.mpr hv,not_le.mpr hv']
    · have hv' : 3/2 ≤ v' := le_of_not_gt (mt h.mpr (not_lt.mpr hv))
      simp [hv,hv',not_lt.mpr hv,not_lt.mpr hv']
  · rcases lt_or_ge v' (3/2) with hv'|hv'
    · simp [h,hv',not_le.mpr hv']
    · simp [h,hv',not_lt.mpr hv']
  · rcases lt_or_ge v (3/2) with hv|hv
    · simp [h,hv,not_le.mpr hv]
    · simp [h,hv,not_lt.mpr hv]

/-- Proposition 5.3. The charge of a single read is controlled by the
angle changes with all incoming squared amplitudes evaluated at X. -/
theorem charge_angle (hj : j ≤ G.k) (hx : x ∈ G.centers j) (U b c : ℝ)
    (X Y : Occupation d L)
    (hcut : j = 0 → (u G U X j x < 3/2 ↔ u G U Y j x < 3/2) ∨
      Real.sin (G.angle U b c j false (u G U X j x)) = 0 ∨
      Real.sin (G.angle U b c j false (u G U Y j x)) = 0) :
    let α := fun V => G.angle U b c j false (u G U V j x)
    let β := fun V => ramp (8 * u G U V j x / b - 1)
    let γ := fun V => ramp (32 * n G V j x - 1)
    charge (d := d) j (weights G U b c j x) X Y ≤
      4 * ((α X - α Y)^2 +
        if j = 0 then Real.sin (α X)^2 *
          ((β X - β Y)^2 + Real.cos (β X)^2 * (γ X - γ Y)^2) else 0) := by
  intro α β γ
  let δ (m : Mark) :=
    (weights G U b c j x m X - weights G U b c j x m Y)^2
  have hn := norm_weights hj hx U b c
  have hδ : charge (d := d) j (weights G U b c j x) X Y ≤
      ∑ m ∈ labels j, δ m := by
    calc
      _ ≤ 2 * charge (d := d) j (weights G U b c j x) X Y :=
        le_mul_of_one_le_left (Record.charge_nonneg (d := d) hn X Y) (by norm_num)
      _ = _ := charge_sq (d := d) hn X Y
  refine hδ.trans ?_
  by_cases hj₀ : j = 0
  · have hl : labels j = {.full,.low,.negative,.thin,.high} := by
      ext m
      cases m <;> simp [labels,permitted,fine,hj₀]
    have he : (∑ m ∈ labels j, δ m) =
        δ .full + (δ .low + (δ .negative + (δ .thin + δ .high))) := by
      simp [hl]
    have hs : δ .thin + δ .high =
        (Real.sin (α X) * Real.sin (β X) - Real.sin (α Y) * Real.sin (β Y))^2 :=
      sharp_angle_sq (u G U X j x) (u G U Y j x)
        (Real.sin (α X)) (Real.sin (α Y))
        (Real.sin (β X)) (Real.sin (β Y)) (hcut hj₀)
    rw [ite_eq_left hj₀,he,hs]
    exact fine_angle_sq (α X) (α Y) (β X) (β Y) (γ X) (γ Y)
  · have hl : labels j = {.full,.neither} := by
      ext m
      cases m <;> simp [labels,permitted,hj₀]
    have he : (∑ m ∈ labels j, δ m) = δ .full + δ .neither := by
      simp [hl]
    rw [ite_eq_right hj₀,add_zero,he]
    exact (angle_chord_sq (α X) (α Y)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

end FromZero.Record
