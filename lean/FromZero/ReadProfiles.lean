-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourLaw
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

def readSet (t : G.Record) (i : ℕ) :=
  (G.centers i).filter fun a => G.tag t i a ≠ .none

lemma read_nearby (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0) (hi : i < G.k) :
    readSet G t i ⊆ zone (N G t) (3*G.sideAt (i+1)) := by
  intro a ha
  obtain ⟨ha,hr⟩ := Finset.mem_filter.mp ha
  let p := cornerOf (G.sideAt (i+1)) a
  have hp : p ∈ G.centers (i+1) := cornerOf_mem_corners a
  have hap : a ∈ cube (G.sideAt (i+1)) p := mem_cube_cornerOf (side_pos G _) a
  have he : G.expanded t (i+1) p := ⟨Nat.succ_pos _,a,ha,hap,hr⟩
  have hy : ∃ y ∈ G.triple (i+1) p, y ∈ N G t := by
    rcases expanded_reason G ht hi hp he with h|h
    · obtain ⟨y,hy,hy'⟩ := has_sparse G hu hb ht hX hi hp
        (by simp [nonfull,h] : nonfull G t (i+1) p)
      exact ⟨y,center_in_front G hi hp hy,hy'⟩
    exact close_in_triple G hi hp h
  obtain ⟨y,hy,hy'⟩ := hy
  obtain ⟨z,hz,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hz,hzp⟩ := Finset.mem_filter.mp hz
  rw [block_membership G hi hz] at hy
  have hdist : G.sideAt (i+1) ≤ L := Nat.le_of_dvd (NeZero.pos L) (level_dvd G hi)
  have h₁ := torusMaxDist_lt_of_mem_cube (side_pos G _) hdist hap (self_mem_cube (side_pos G _) p)
  have h₂ := torusMaxDist_lt_of_mem_cube (side_pos G _) hdist
    (self_mem_cube (side_pos G _) z) (Finset.mem_filter.mp hy).2
  rw [Whitney.torusMaxDist_comm] at hzp
  refine in_zone.mpr ⟨y,hy',?_⟩
  have h₃ := Whitney.torusMaxDist_triangle a p z
  have h₄ := Whitney.torusMaxDist_triangle a z y
  omega

/-- For a price multiplied by the squared noise, it suffices to bound
the entire neighborhood of the parent. The same estimate pays for all
read blocks below the top, irrespective of the label. -/
theorem read_profile_mass (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0) (hi : i < G.k) :
    profileMass G X i (readSet G t i) ≤ overlapFactor d *
      (sparseMass G t X + 55^d.toNat * (G.mult (i+1):ℝ)^d.toNat * P G U t X *
        densityCap G U) := by
  have h₀ := sparseMass_nn G t X
  have h₁ := densityCap_pos G hu
  have h₂ : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have h₃ := read_nearby G hu hb ht hX hi
  refine profile_mass G hi.le (Finset.filter_subset _ _) (by positivity) ?_
  intro r hr
  have hq : G.q ≤ G.sideAt (i+1) := Nat.le_mul_of_pos_left _ (G.positive (i+1))
  have hle := Nat.le_of_dvd (side_pos G (i+1)) (side_dvd G (Nat.le_succ i))
  have hq' := Nat.mul_le_mul_left r hq
  have hr' : G.sideAt (i+1) ≤ r * G.sideAt (i+1) := Nat.le_mul_of_pos_left _ hr
  refine growing_mass G hu hb ht hX hr (Finset.Subset.refl _) h₃
    (R := 24 * (r * G.sideAt (i+1))) (by omega) ?_
  have he : 27*G.mult (i+1)*r*G.q = 27*(r*G.sideAt (i+1)) := by
    unfold Layout.sideAt
    ring
  have hz := zone_bound G hu t X (w := 27 * G.mult (i+1))
    (zone_mono h₃ (show 24 * (r * G.sideAt (i+1)) + 3*G.sideAt (i+1) ≤
      27*G.mult (i+1)*r*G.q by rw [he]; omega)) hr
  refine hz.trans ?_
  rw [← mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ?_ _) h₂) (by positivity)
  push_cast
  linarith only [show (1:ℝ) ≤ G.mult (i+1) by exact_mod_cast G.positive (i+1)]

end FromZero.Contours
