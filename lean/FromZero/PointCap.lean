-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafTarget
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

lemma profile_sum (G : Layout d L) (hi : i ≤ G.k) (x : V d L) :
    ∑ a ∈ G.centers i, profile G i a x ≤ overlapFactor d := by
  let m (a z : V d L) := Whitney.torusDist (G.support i a) z
  have h := pair_shell (T := {x}) (n := d.toNat) G.grid.positive m
    (fun _ => (1:ℝ)) (fun _ => zero_le_one) (by positivity) zero_le_one
    (fun _ hr z _ => profile_overlap G hi (Finset.Subset.refl _) z hr)
    (by
      intro r hr
      rw [one_mul]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => zero_le_one)) ?_
      rw [Finset.sum_singleton]
      exact one_le_pow₀ (by exact_mod_cast hr))
  simp only [Finset.sum_singleton,mul_one] at h
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) h
  have h₁ : (G.support i a).Nonempty := ⟨a,support_self G hi ha⟩
  rw [profile,decay,ite_eq_left h₁]

lemma noise_sq (G : Layout d L) (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (U c : ℝ) (i : ℕ) :
    G.noise U b c i ^ 2 ≤ 4 := by
  have hg := (mid_bound hb i).2.1
  have hk : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
  have he : Real.exp (-G.steep U b c i * Layout.gap b i / 12) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hg.le) (by norm_num))
  have hp : 0 ≤ G.noise U b c i := by unfold Layout.noise; positivity
  have h : G.noise U b c i ≤ 2 :=
    (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ Real.pi/2) he).trans
      (by linarith only [Real.pi_lt_four])
  exact (pow_le_pow_left₀ hp h 2).trans (by norm_num)

lemma slope_bound (G : Layout d L) (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (i : ℕ) :
    slopeSq G U b c i ≤ G.scale U 0 * (1/2:ℝ)^(i+1) := by
  have hq := unit_volume_pos G hu 0
  have hg := (mid_bound hb i).2
  apply le_of_mul_le_mul_right _ hq
  refine (mul_le_mul_of_nonneg_left (Record.base_scale_le_level G hu i)
    (slopeSq_nn G hu b c i)).trans ?_
  rw [slope_eq G hu hb.1 hc.1]
  have hc' := hc.1
  have hv : c * Layout.gap b i ≤ 1 :=
    (mul_le_of_le_one_left hg.1.le hc.2).trans (hg.2.trans (by norm_num))
  have hw := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ (1/2:ℝ)^(i+1) * G.scale U 0 ^ 2 by positivity)
  linarith only [hw]

lemma weight_bound (G : Layout d L) (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (i : ℕ) (z : Mark) :
    seedNodeWeight G U b c i z ≤ G.scale U 0 * (1/2:ℝ)^(i+1) * 5 := by
  have hq := unit_volume_pos G hu 0
  have h : ind (z ≠ .full) ≤ 1 := by unfold ind; split <;> norm_num
  exact mul_le_mul (slope_bound G hu hb hc i)
    (by linarith only [h,noise_sq G hb U c i]) (add_nonneg (ind_nonnegative _) (sq_nonneg _))
    (by positivity)

theorem point_cap (G : Layout d L) (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (t : G.Record) (x : V d L) :
    seed G U b c t x ≤ (1 / G.scale U 0 ^ (d.toNat+2)) +
      (Real.sqrt U)⁻¹ * (5 * G.scale U 0 * overlapFactor d) := by
  have hq := unit_volume_pos G hu 0
  have ho := overlap_pos d
  rw [seed]
  refine add_le_add (div_le_div_of_nonneg_right (decay_mem_Icc G _ _ _).2 (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (mul_le_of_le_one_right
    (by positivity : 0 ≤ 5 * G.scale U 0 * overlapFactor d) (Record.finite_discount G.k))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : i.val ≤ G.k := Nat.le_of_lt_succ i.isLt
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (profile_sum G hi x)
    (by positivity : 0 ≤ G.scale U 0 * (1/2:ℝ)^(i.val+1) * 5)).trans_eq (by ring))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · exact mul_nonneg (by positivity) (profile_nonnegative G _ _ _)
  exact mul_le_mul_of_nonneg_right (weight_bound G hu hb hc i _) (profile_nonnegative G _ _ _)

end FromZero.Leaf
