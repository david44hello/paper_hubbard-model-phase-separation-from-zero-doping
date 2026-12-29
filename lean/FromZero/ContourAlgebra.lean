-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourSetup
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


/-- A nonfull block either lacks a fixed fraction of full cells,
or contains enough mixed cells to pay for that deficit. -/
lemma alternatives {f n z p w m γ v : ℝ}
    (hf : 0 ≤ f) (hn : 0 ≤ n) (he : f+n=z) (hw : 0 ≤ w)
    (hm : w + γ ≤ m) (hl : f*(1-w) ≤ z*v)
    (hu : z*v ≤ f*(2+w) + n/4 + p)
    (hv : v ≤ 1-m ∨ 2+m ≤ v) :
    γ*z ≤ n ∨ γ*z ≤ p := by
  have hz : 0 ≤ z := he ▸ add_nonneg hf hn
  have hgap := mul_le_mul_of_nonneg_right hm hz
  rcases hv with hv|hv
  · left
    have h₁ := mul_le_mul_of_nonneg_left hv hz
    linarith only [hl,hgap,h₁,mul_nonneg hn hw,congrArg (fun a => a*(1-w)) he]
  right
  have h₂ := mul_le_mul_of_nonneg_left hv hz
  linarith only [hu,hgap,h₂,hn,mul_nonneg hn hw,congrArg (fun a => a*(2+w)) he]

lemma small_or_many_full {f n z p w v : ℝ}
    (hf : 0 ≤ f) (he : f+n=z) (hw : w ≤ 1/4)
    (hu : z*v ≤ f*(2+w)+n/4+p) (hv : 1/2 ≤ v) (hn : 0 ≤ n) :
    z ≤ 8*f + 4*p := by
  have hz : 0 ≤ z := he ▸ add_nonneg hf hn
  linarith only [he,hu,mul_le_mul_of_nonneg_left hw hf,mul_le_mul_of_nonneg_left hv hz]

lemma mixed_product {f n z p w m γ v : ℝ}
    (hf : 0 ≤ f) (hn : 0 ≤ n) (he : f+n=z) (hw : 0 ≤ w)
    (hw' : w ≤ 1/4) (hp : 0 ≤ p) (hm : w + γ ≤ m) (hl : f*(1-w) ≤ z*v)
    (hu : z*v ≤ f*(2+w) + n/4 + p)
    (hv : v ≤ 1-m ∨ 2+m ≤ v) (hv' : 1/2 ≤ v) :
    γ*z*z ≤ 8*(f*n) + 4*z*p := by
  have hz : 0 ≤ z := he ▸ add_nonneg hf hn
  rcases alternatives hf hn he hw hm hl hu hv with h|h
  · have hh := small_or_many_full hf he hw' hu hv' hn
    linarith only [mul_le_mul_of_nonneg_right h hz,mul_le_mul_of_nonneg_right hh hn,
      mul_le_mul_of_nonneg_right (show n ≤ z by linarith only [he,hf]) hp]
  linarith only [mul_le_mul_of_nonneg_right h hz,mul_nonneg hf hn,mul_nonneg hz hp]

def areaRate (d : Dim) := 1 / (8 * 3^d.toNat + 4 : ℝ)

lemma areaRate_pos (d : Dim) : 0 < areaRate d := by unfold areaRate; positivity

lemma areaRate_le (d : Dim) : areaRate d ≤ 1 := by
  unfold areaRate
  exact div_le_one_of_le₀ (by linarith [show 0 ≤ (3:ℝ)^d.toNat by positivity]) (by positivity)

lemma area_bound (d : Dim) {γ f n p m : ℝ} (hm : 1 ≤ m) (hp : 0 ≤ p)
    (he : γ * m^d.toNat * m^d.toNat ≤ 8 * (f*n) + 4 * m^d.toNat * p)
    (hi : f*n ≤ 3^d.toNat * m^(d.toNat+1) * p) :
    areaRate d * γ * m^(d.toNat-1) ≤ p := by
  have hm' := zero_lt_one.trans_le hm
  have hv : m^d.toNat * p ≤ m^(d.toNat+1) * p :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (Nat.le_succ d.toNat)) hp
  have hh : γ * m^d.toNat * m^d.toNat ≤
      (8 * (3:ℝ)^d.toNat + 4)*m^(d.toNat+1)*p := by linarith only [he,hi,hv]
  have hpow : m^d.toNat * m^d.toNat = m^(d.toNat-1) * m^(d.toNat+1) := by
    rw [← pow_add,← pow_add,show d.toNat+d.toNat=d.toNat-1+(d.toNat+1) by cases d <;> decide]
  rw [mul_assoc,hpow] at hh
  have hb : γ * m^(d.toNat-1) ≤ (8 * (3:ℝ)^d.toNat + 4)*p := by
    apply le_of_mul_le_mul_right _ (pow_pos hm' (d.toNat+1))
    linarith only [hh]
  rw [areaRate,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hb]

end FromZero.Contours
