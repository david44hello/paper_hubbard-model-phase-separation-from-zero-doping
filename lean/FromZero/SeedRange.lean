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

lemma small_seeds {S : ℝ} (hu : 0 < U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hS : 4 ≤ S) (hG : G.scale U 0 ∈ Set.Icc S (S+1))
    (hhigh : (20 * (S+1) * overlapFactor d)^2 ≤ U)
    (t : G.Record) (x : V d L) :
    seed G U b c t x ≤ 1/2 := by
  have hs := hS.trans hG.1
  have hp := unit_volume_pos G hu 0
  have h₁ : 1 / G.scale U 0 ^ (d.toNat+2) ≤ (1:ℝ)/4 := by
    exact one_div_le_one_div_of_le (by norm_num) (hs.trans
      (le_self_pow₀ (show 1 ≤ G.scale U 0 by linarith only [hs]) (by omega)))
  have h₂ : (Real.sqrt U)⁻¹ * (5 * G.scale U 0 * overlapFactor d) ≤ 1/4 := by
    rw [← div_eq_inv_mul,div_le_iff₀ (Real.sqrt_pos.mpr hu)]
    linarith only [Real.le_sqrt_of_sq_le hhigh,
      mul_le_mul_of_nonneg_right hG.2 (overlap_pos d).le]
  exact (point_cap G hu hb hc t x).trans ((add_le_add h₁ h₂).trans (by norm_num))

lemma diagonal_eventual (d : Dim) (M : ℕ) {B δ S : ℝ}
    (hK : 0 ≤ K) (hC : 0 < C) (hb : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L,
    rangeOf G M G.k U S →
      2*K*(C/U)*B*collarFactor d G.M (G.scale U 0) ≤ δ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (2*K*C*B*collarFactor d M (S+1)/δ)] with U hu ht
  intro L inst G hg
  rw [hg.2.1]
  refine (mul_le_mul_of_nonneg_left (collarFactor_mono d M
    (unit_volume_pos G hu 0).le hg.2.2.2.2) (by positivity : 0 ≤ 2*K*(C/U)*B)).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hu]
  exact (div_le_iff₀' hδ).mp ht

lemma q_large (hu : 0 < U) (hr : 1 ≤ polaronR d U) (hs : C ≤ G.scale U 0) :
    C ≤ (G.q:ℝ) := by
  rw [q_scale G hu]
  exact hs.trans (le_mul_of_one_le_right (unit_volume_pos G hu 0).le hr)

end FromZero.Leaf
