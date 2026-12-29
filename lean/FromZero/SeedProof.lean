-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedCoefficients
public import FromZero.SeedSmall
public import FromZero.SeedTarget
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

open ChainRate

lemma absorb_seed {w v A B δ p a n e r h : ℝ}
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hp : 0 ≤ p)
    (hB : 0 ≤ B) (he : 0 ≤ e) (hh : 0 ≤ h)
    (hwA : w*A ≤ δ/2) (hw' : w ≤ 1) (hvB : v*B ≤ δ/2) (hv' : v ≤ 1)
    (ha : a ≤ A*p) (hn : n ≤ B*p + e*h) (her : e ≤ r) :
    w * (a + v*n) ≤ δ*p + r*h := by
  have h₁ := (mul_le_mul_of_nonneg_left ha hw).trans_eq (mul_assoc w A p).symm
  have h₂ : v*n ≤ δ/2*p + r*h := by
    refine (mul_le_mul_of_nonneg_left hn hv).trans ?_
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hvB hp)
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left he hv').trans her) hh)
  have hr := he.trans her
  have hδ := (mul_nonneg hv hB).trans hvB
  have h₃ := (mul_le_mul_of_nonneg_left h₂ hw).trans
    (mul_le_of_le_one_left (add_nonneg (mul_nonneg hδ hp) (mul_nonneg hr hh)) hw')
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hwA hp]

lemma nodeFactor_nn (d : Dim) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ nodeFactor d s := by
  have hs₀ := zero_lt_one.trans_le hs
  have ho := overlap_pos d
  have hb := baseFactor_pos d
  unfold nodeFactor
  positivity

theorem seed_bound {R C δ : ℝ} (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U)
    (hC : 0 < C) (hR : 1 ≤ R) (ho : overlapFactor d ≤ R)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hs : 1 ≤ G.scale U 0)
    (hsmall :
      ((G.scale U 0 ^ 2)⁻¹ + C/U * polaronR d U ^ (-d.toReal)) * baseFactor d ≤ δ/2 ∧
      ((G.scale U 0 ^ 2)⁻¹ + C/U * polaronR d U ^ (-d.toReal)) ≤ 1 ∧
      (Real.sqrt U)⁻¹ * nodeFactor d (G.scale U 0) ≤ δ/2)
    (hdec : ∀ i < G.k, levelLoss 1 G U b c i * G.scale U (i+1)^d.toNat ≤ (1/2:ℝ)^(i+1)) :
    Record.seedPrice G U b c (C/U) δ (levelLoss R G U b c G.k) := by
  intro t ht X ha hX
  have hu' := zero_lt_one.trans_le hu
  have hR' := zero_lt_one.trans_le hr
  have h₁ := node_sum G hu' hb hc hs ht hX hdec
  have h₂ := factor_bounds G hu hr hb hs ht hX ha
  have h₃ := Record.rate_order hu' zero_le_one hR (overlap_pos d).le
    (by rwa [mul_one]) G b c G.k
  have hz := Record.costs_nn hu' G b c t X
  have hp : 0 ≤ FromZero.penalty G U b c t X := add_nonneg hz.1 hz.2
  have hu₁ : (Real.sqrt U)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hu)
  have he := mul_nonneg (overlap_pos d).le (Record.levelLoss_nn hu' zero_le_one G b c G.k)
  rw [sharp_charge X ha,← mul_assoc _ (overlapFactor d),mul_comm _ (overlapFactor d)] at h₁
  rw [Record.pathRatio,count_seed]
  exact absorb_seed (by positivity) (by positivity) hp (nodeFactor_nn d hs) he (Nat.cast_nonneg _)
    hsmall.1 hsmall.2.1 hsmall.2.2 hu₁ h₂.1 (h₁.trans (add_le_add h₂.2 le_rfl)) h₃

theorem seed_goal (d : Dim) (D : Setup) : SeedGoal d D := by
  have hC : 0 < D.C := by linarith only [D.hu]
  unfold SeedGoal
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (overlapFactor d)] with R hR ho
  intro b hb m _ δ hδ c hc
  filter_upwards [seed_small d hC (baseFactor_pos d) hδ (nodeFactor d) (nodeFactor_mono d),
    next_scale_decay d zero_le_one hb.1 hc.1 d.toNat zero_lt_one] with S hsm hdec
  filter_upwards [hsm] with U hu
  intro L inst G hG _
  have hs := hG.1.2.2.2.1
  refine seed_bound G hu.1 hu.2.1 hC hR ho hb hc hs (hu.2.2 _ hG.2.2.2) ?_
  simpa only [one_mul] using hdec U L G hG.2.2.2.1 hG.1.2.1

/-- Proposition 5.3 on the prescribed grid. All larger choices of the
constant in the rapid rate use the same steepness threshold. -/
theorem chain_rate (d : Dim) (D : Setup) :
    ∃ lim : ℝ → ℝ, ∀ᶠ R : ℝ in atTop, ProductGrid.Chain d D (ChainRate.a d R) lim :=
  chain_of_seed_goal (seed_goal d D)

theorem product_chain (d : Dim) : ProductGrid.ChainLaw d := by
  intro D
  obtain ⟨lim,hlim⟩ := chain_rate d D
  obtain ⟨R,hR⟩ := hlim.exists
  exact ⟨_,lim,hR⟩

end FromZero.Contours
