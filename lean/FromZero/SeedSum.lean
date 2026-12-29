-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedCharge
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

lemma sparse_coefficient (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (i : ℕ) :
    slopeSq G U b c i * (G.scale U i / Layout.gap b i) =
    c * G.scale U 0 ^ 2 * (1/2:ℝ)^(i+1) := by
  have hg : 0 < Layout.gap b i := by unfold Layout.gap; positivity
  rw [← mul_div_assoc,slope_eq G hu hb hc,div_eq_iff hg.ne']
  ring

lemma sharp_charge (X : Occupation d L) (ha : allowed (defects (d := d) X)) :
    ∑ z, realProb d X z =
      (((Match.holes (defects (d := d) X)).card - (doubles (defects (d := d) X)).card : ℕ) : ℝ) := by
  rw [Nat.cast_sub ha,eq_sub_iff_add_eq]
  exact torus_mass (d := d) (bare_bounded d L) ha

lemma noise_contribution (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : 1 ≤ G.scale U 0) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0) (hi : i < G.k)
    (hdec : levelLoss 1 G U b c i * G.scale U (i+1)^d.toNat ≤ (1/2:ℝ)^(i+1)) :
    slopeSq G U b c i * G.noise U b c i ^ 2 * profileMass G X i (readSet G t i) ≤
      (1/2:ℝ)^(i+1) * nodeBasis G U t X := by
  have h₁ := mul_nonneg (slopeSq_nn G hu b c i) (sq_nonneg (G.noise U b c i))
  have h₂ := unit_volume_pos G hu (i+1)
  refine (mul_le_mul_of_nonneg_left (read_profile_cap G hu hb hs ht hX hi) h₁).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (noise_le_loss G hu hs b c i) (by positivity)).trans hdec) (nodeBasis_nn G hu t X)

theorem node_sum (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hs : 1 ≤ G.scale U 0) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0)
    (hdec : ∀ i < G.k, levelLoss 1 G U b c i * G.scale U (i+1)^d.toNat ≤ (1/2:ℝ)^(i+1)) :
    seedNodeSum G U b c t (count (bare (d := d)) (defects (d := d) X)) ≤
      (G.scale U 0 ^ 2 + 1) * nodeBasis G U t X +
        levelLoss 1 G U b c G.k * (overlapFactor d * ∑ z, realProb d X z) := by
  have hp := nodeBasis_nn G hu t X
  rw [seed_levels]
  refine Record.small_sum (f := seedLevel G U b c t X) (by positivity) ?_
  intro i hi
  have hsp : slopeSq G U b c i * profileMass G X i (nonfullSet G t i) ≤
      G.scale U 0 ^ 2 * (1/2:ℝ)^(i+1) * nodeBasis G U t X := by
    refine (mul_le_mul_of_nonneg_left (sparse_profile_cap G hu hb hs ht hX hi)
      (slopeSq_nn G hu b c i)).trans ?_
    rw [← mul_assoc,sparse_coefficient G hu hb.1 hc.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (sq_nonneg _) hc.2) (by positivity)) hp
  unfold seedLevel
  rcases hi.eq_or_lt with rfl|hi
  · rw [ite_eq_left rfl]
    refine add_le_add (hsp.trans ?_) ?_
    · linarith only [mul_nonneg (show 0 ≤ (1/2:ℝ)^(G.k+1) by positivity) hp]
    have hA := all_profiles G (i := G.k) le_rfl X
      (S := readSet G t G.k) (Finset.filter_subset _ _)
    have h₁ := mul_nonneg (slopeSq_nn G hu b c G.k) (sq_nonneg (G.noise U b c G.k))
    exact (mul_le_mul_of_nonneg_left hA h₁).trans (mul_le_mul_of_nonneg_right
      (noise_le_loss G hu hs b c _) (mul_nonneg (overlap_pos d).le
        (Finset.sum_nonneg fun _ _ => realProb_nonneg _)))
  rw [ite_eq_right hi.ne,add_zero]
  have hn := noise_contribution G hu hb hs ht hX hi (hdec i hi)
  exact (add_le_add hsp hn).trans_eq (by ring)

end FromZero.Contours
