-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RegionPrice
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

open WeakExchange.Absorb Clean HubbardCoexistence.Phys
variable {ψ : Vec d L} {K γ τ α : ℝ} {M r : ℕ}

def outerTail (d : Dim) (M : ℕ) (K : ℝ) :=
  147456 * (2:ℝ)^19 * K * ((2:ℝ)*M+1)^d.toNat * (1/2:ℝ)^M

lemma grid_factor_pos (d : Dim) : 0 < gridFactor d := by
  unfold gridFactor
  positivity

lemma exchange_width (G : Layout d L) (U : ℝ) :
    WeakExchange.width d (exchangeJ U) G.q = G.scale U 0 := by
  rw [width,show 4 / exchangeJ U = U from exchange_of_inverse U,Layout.scale,Layout.sideAt,G.base,one_mul]

lemma radius_count (G : Layout d L) (t : G.Record) (hu : 0 < U)
    (hM : 20 ≤ G.M) (hn : ‖ψ‖ = 1) :
    (radiusLaw G.M hM).mean (fun r => ((boundaryCubes G t r.1).card:ℝ)) ≤
      61450 * gridFactor d * avg (d := d) ψ (P G U t) := by
  have h := mean_collarBoundary_mul_nsq_le G.grid (by norm_num : (0:ℝ) < 1)
    (phase G t) (marker d L) hM
  simp only [marker_unit,mul_one] at h
  simp only [boundaryCubes,inside_eq]
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (marker_payment G t hu 1 hn) (by norm_num))

lemma radius_charge (G : Layout d L) (t : G.Record) (hu : 0 < U)
    (hM : 20 ≤ G.M) (hn : ‖ψ‖ = 1)
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (hz : 147456*K ≤ γ * G.scale U 0)
    (g : V d L → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hcap : ∀ x ∈ eligible G t, g x ≤ 2 * G.scale U 0 ^ d.toNat) :
    let π := radiusLaw G.M hM
    let z := G.scale U 0
    π.mean (fun r => K/z * ∑ x ∈ boundaryCubes G t r.1, g x) ≤
      π.mean (fun r => γ * ∑ x ∈ earns G t r.1, g x) +
        outerTail d G.M K * (z^(d.toNat-1) * (gridFactor d * avg (d := d) ψ (P G U t))) := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have h := mean_collarBoundary_charge_absorb G.grid hj hk hc (phase G t)
    (marker d L) hM g hg (by rw [exchange_width,marker_unit,mul_one]; exact hcap)
    (by rwa [exchange_width])
  dsimp only at h
  rw [exchange_width] at h
  simp only [boundaryCubes,inside_eq]
  have hz' := unit_volume_pos G hu 0
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (marker_payment G t hu (exchangeJ U) hn)
      (pow_pos hz' _).le) (by positivity)) _)

def chargePrice (G : Layout d L) (t : G.Record) (r : ℕ) (U τ K : ℝ) (g : V d L → ℝ) :=
  τ * G.scale U 0 ^ (d.toNat-1) * (boundaryCubes G t r).card +
    K / G.scale U 0 * ∑ a ∈ boundaryCubes G t r, g a

def allowance (d : Dim) (M : ℕ) (τ K : ℝ) :=
  (τ * 61450 + outerTail d M K) * gridFactor d

theorem average_price (G : Layout d L) (t : G.Record) (hu : 0 < U)
    (hM : 20 ≤ G.M) (hn : ‖ψ‖ = 1)
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (ht : 0 ≤ τ) (hz : 147456*K ≤ γ * G.scale U 0)
    (hprice : allowance d G.M τ K ≤ 2 * unitPrice d b α)
    (g : V d L → ℝ) (hg : ∀ a, 0 ≤ g a)
    (hcap : ∀ a ∈ eligible G t, g a ≤ 2 * G.scale U 0 ^ d.toNat) :
    let π := radiusLaw G.M hM
    π.mean (fun r => chargePrice G t r.1 U τ K g) ≤
      π.mean (fun r => γ * ∑ x ∈ earns G t r.1, g x) +
        2 * unitPrice d b α * area G U t ψ := by
  have h₁ := radius_charge G t hu hM hn hk hc hz g hg hcap
  have h₂ := radius_count G t hu hM hn
  have hs := unit_volume_pos G hu 0
  have hp := avg_nonnegative ψ (f := P G U t) (fun X => pay_nonnegative G hu t X _)
  have h₃ := mul_le_mul_of_nonneg_right hprice
    (mul_nonneg (pow_pos hs (d.toNat-1)).le hp)
  simp only [chargePrice,Law.mean_add,Law.mean_scale,area] at h₁ ⊢
  unfold allowance at h₃
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂
    (mul_nonneg ht (pow_pos hs (d.toNat-1)).le)]

end FromZero.Leaf
