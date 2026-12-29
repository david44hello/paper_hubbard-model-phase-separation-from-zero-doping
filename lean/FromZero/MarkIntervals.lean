-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.AllHoles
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


variable {a : V d L} {v : ℝ}

def inWindow (b N : ℝ) (m : Mark) (v : ℝ) : Prop :=
  match m with
  | .full => 1-b ≤ v ∧ v ≤ 2+b
  | .thin => b/8 ≤ v ∧ v ≤ 1-3*b/4
  | .high => 2+3*b/4 ≤ v
  | .low => v ≤ b/4 ∧ 1/32 ≤ N*v
  | .negative => v ≤ b/4 ∧ N*v ≤ 1/16
  | _ => True

lemma zero_angle (G : Layout d L) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hv : v ∈ Set.Icc (1-3*b/4) (2+3*b/4)) :
    G.angle U b c 0 false v = 0 := by
  have hg := (mid_bound hb 0).2.1
  have he : Layout.mid b 0 = 3*b/4 := by
    norm_num [Layout.mid,Layout.prior,Layout.margin]
    ring
  let r := max (1 - Layout.mid b 0 - v) (v - 2 - Layout.mid b 0)
  have h : r ≤ 0 := max_le (by linarith [hv.1]) (by linarith [hv.2])
  change (if r ≤ Layout.gap b 0 / 12 then _ else _) = _
  rw [ite_eq_left (show r ≤ Layout.gap b 0 / 12 by linarith)]
  change G.noise U b c 0 * (max 0 r / (Layout.gap b 0 / 12)) = 0
  rw [max_eq_left h,zero_div,mul_zero]

lemma ramp_low {z : ℝ} (h : z ≤ 0) : ramp z = 0 := by
  rw [ramp,max_eq_left h,min_eq_right zero_le_one,mul_zero]

lemma ramp_top {z : ℝ} (h : 1 ≤ z) : ramp z = Real.pi/2 := by
  rw [ramp,min_eq_left (h.trans (le_max_right _ _)),mul_one]

lemma ramp_mixed (hb : 0 < b) (he : Real.sin (ramp (8*v/b - 1)) ≠ 0) : b/8 ≤ v := by
  by_contra! hh
  have h : 8*v/b - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hb).mpr (by linarith))
  exact he (by rw [ramp_low h,Real.sin_zero])

lemma ramp_few (hb : 0 < b) (he : Real.cos (ramp (8*v/b - 1)) ≠ 0) : v ≤ b/4 := by
  by_contra! hh
  have h : 1 ≤ 8*v/b - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hb]
    linarith
  exact he (by rw [ramp_top h,Real.cos_pi_div_two])

theorem mark_window (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ha : a ∈ G.centers 0) (hX : amp G U b c t X ≠ 0) :
    inWindow b (rhoStarConst d * G.scale U 0 ^ d.toNat) (G.tag t 0 a) (u G U X 0 a) := by
  have he := factor_ne_zero G hX (Nat.zero_le _) ha
  have hn : rhoStarConst d * G.scale U 0 ^ d.toNat * u G U X 0 a = n G X 0 a :=
    mul_div_cancel₀ _ (mul_pos (Sec1.rhoStarConst_pos d)
      (pow_pos (unit_volume_pos G hu 0) d.toNat)).ne'
  have hout (h : Real.sin (G.angle U b c 0 false (u G U X 0 a)) ≠ 0) :
      u G U X 0 a ∉ Set.Icc (1-3*b/4) (2+3*b/4) :=
    fun hc => h (by rw [zero_angle G hb hc,Real.sin_zero])
  cases hm : G.tag t 0 a <;> rw [hm] at he <;> simp only [inWindow]
  case full =>
    have h := full_angle_window G (U := U) (c₅ := c) (i := 0) (v := u G U X 0 a) hb he
    rw [show Layout.margin b 0 = b by norm_num [Layout.margin]] at h
    exact h
  case thin =>
    simp only [Labels.factor,ne_eq] at he
    split at he
    · rename_i hv
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
      exact ⟨ramp_mixed hb.1 h₂,le_of_not_gt fun h => hout h₁ ⟨h.le,by linarith [hb.1]⟩⟩
    exact (he rfl).elim
  case high =>
    simp only [Labels.factor,ne_eq] at he
    split at he
    · rename_i hv
      exact le_of_not_gt fun h => hout (mul_ne_zero_iff.mp he).1 ⟨by linarith [hb.1],h.le⟩
    exact (he rfl).elim
  case low =>
    simp only [Labels.factor] at he
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
    rw [hn]
    refine ⟨ramp_few hb.1 (mul_ne_zero_iff.mp h₁).2,?_⟩
    by_contra! h
    exact h₂ (by rw [ramp_low (by linarith),Real.sin_zero])
  case negative =>
    simp only [Labels.factor] at he
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
    rw [hn]
    refine ⟨ramp_few hb.1 (mul_ne_zero_iff.mp h₁).2,?_⟩
    by_contra! h
    exact h₂ (by rw [ramp_top (by linarith),Real.cos_pi_div_two])

end FromZero.Leaf
