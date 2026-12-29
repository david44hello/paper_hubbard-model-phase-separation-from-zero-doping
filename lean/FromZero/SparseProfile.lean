-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProfileMass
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

lemma nonfull_nearby (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0) (hi : i ≤ G.k) :
    nonfullSet G t i ⊆ zone (N G t) (G.sideAt i) := by
  intro a ha
  obtain ⟨ha,hn⟩ := Finset.mem_filter.mp ha
  obtain ⟨y,hy,hy'⟩ := has_sparse G hu hb ht hX hi ha hn
  rw [block_membership G hi ha] at hy
  exact in_zone.mpr ⟨y,hy',(torusMaxDist_lt_of_mem_cube (side_pos G _)
    (Nat.le_of_dvd (NeZero.pos _) (level_dvd G hi)) (self_mem_cube (side_pos G i) a)
      (Finset.mem_filter.mp hy).2).le⟩

lemma zone_cost_large (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (i : ℕ) :
    (43:ℝ)^d.toNat ≤ zoneFactor d / Layout.gap b i * (G.mult i:ℝ) := by
  have hg := (mid_bound hb i).2
  have hz := factor_large d
  have hp : 0 ≤ zoneFactor d := le_trans (by positivity) hz
  refine hz.trans (((le_div_iff₀ hg.1).mpr
    (mul_le_of_le_one_right hp (hg.2.trans (by norm_num)))).trans ?_)
  exact le_mul_of_one_le_right (div_nonneg hp hg.1.le) (by exact_mod_cast G.positive i)

/-- At small distances use the isoperimetric estimate on enlarged
blocks. At larger distances compare to the boundary of the full set. -/
theorem sparse_profile_mass (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0) (hi : i ≤ G.k) :
    profileMass G X i (nonfullSet G t i) ≤
      overlapFactor d * (sparseMass G t X +
        zoneFactor d / Layout.gap b i * G.mult i * P G U t X * densityCap G U) := by
  have h₀ := sparseMass_nn G t X
  have h₁ := densityCap_pos G hu
  have h₂ : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have h₃ := zone_cost_large G hb i
  have h₄ := nonfull_nearby G hu hb ht hX hi
  have h₅ : 0 ≤ zoneFactor d / Layout.gap b i * G.mult i :=
    (show (0:ℝ) ≤ 43^d.toNat by positivity).trans h₃
  refine profile_mass G hi (Finset.filter_subset _ _) (by positivity) ?_
  intro r hr
  have hq : G.q ≤ G.sideAt i := Nat.le_mul_of_pos_left _ (G.positive i)
  by_cases h : r*G.q ≤ G.sideAt i
  · refine growing_mass G hu hb ht hX hr (Finset.Subset.refl _) h₄
      (R := 20*G.sideAt i) (by omega) ?_
    exact (near_zone G hu hb ht hX hi).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hr)))
  refine growing_mass G hu hb ht hX hr (Finset.Subset.refl _) h₄ (R := 20*r*G.q)
    (by rw [mul_assoc 20]; omega) ?_
  have hz := zone_bound G hu t X (w := 21)
    (zone_mono h₄ (show 20*r*G.q + G.sideAt i ≤ 21*r*G.q by
      rw [mul_assoc 20,mul_assoc 21]; omega)) hr
  norm_num only [Nat.cast_ofNat,show 2*(21:ℝ)+1 = 43 by norm_num] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ h₂) (by positivity))

end FromZero.Contours
