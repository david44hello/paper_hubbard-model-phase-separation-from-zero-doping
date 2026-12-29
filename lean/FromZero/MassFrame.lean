-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DenseFrame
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

open WeakExchange.Absorb Whitney HubbardCoexistence.Phys
variable {I : SetOfSites d L} {r m : ℕ} {y : V d L}

lemma dense_support (hi : NearDense G t r I) (hm : r+10 ≤ G.M)
    (hx : x ∈ denseCubes G t G.M) (hy : G.grid.χ x y ≠ 0) : y ∈ I := by
  by_contra h
  obtain ⟨hf,hnot⟩ := Finset.mem_sdiff.mp hx
  have hc := (Finset.mem_sdiff.mp hf).1
  have hc' := hc
  rw [base_corners] at hc'
  obtain ⟨z,hz,hyz⟩ := G.grid.support x hc' y hy
  have hd : torusMaxDist (foot G y) x ≤ 1 * G.q :=
    torusMaxDist_corners_le_of_mem_cube G.grid.positive G.grid.divides
      (cornerOf_mem_corners _) hc' (foot_mem G y) hz (by omega)
  rw [Whitney.torusMaxDist_comm] at hd
  obtain ⟨_,a,ha,hya⟩ := Finset.mem_filter.mp (outside_thick hi h)
  refine hnot (Finset.mem_filter.mpr ⟨hc,a,ha,
    (Whitney.torusMaxDist_triangle x (foot G y) a).trans ?_⟩)
  refine le_trans ?_ (Nat.mul_le_mul_right G.q hm)
  rw [add_mul] at hya ⊢
  omega

theorem marks_inside (hi : NearDense G t r I) (hm : r+10 ≤ G.M) (X : Occupation d L) :
    ∑ a ∈ denseCubes G t G.M, n G X 0 a ≤ ∑ z ∈ I, realProb d X z := by
  rw [← localSum_total]
  have he : ∑ z ∈ I, realProb d X z =
      ∑ z, if z ∈ I then realProb d X z else 0 := by simp
  rw [he]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [localSum]
  split
  · rw [← Finset.sum_mul]
    have hs : denseCubes G t G.M ⊆ corners d L G.q := by
      rw [← base_corners]
      exact Finset.sdiff_subset.trans Finset.sdiff_subset
    exact mul_le_of_le_one_left (realProb_nonneg z)
      ((Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => sq_nonneg _)).trans_eq (G.grid.partition z))
  rename_i hn
  refine le_of_eq (Finset.sum_eq_zero fun a ha => ?_)
  have h : G.grid.χ a z = 0 := by_contra fun h => hn (dense_support hi hm ha h)
  simp [h]

lemma dense_extent (hi : NearDense G t r I) (hr : 10 ≤ r) :
    I ⊆ (F G t).biUnion (cube G.q) := by
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨foot G z,inside_far hi hz
    (m := 0) (by simp) (by omega),foot_mem G z⟩

def volumeFee (G : Layout d L) (U : ℝ) :=
  ((2*G.M+1:ℕ):ℝ)^d.toNat * G.scale U 0 ^ d.toNat

theorem full_volume (hi : NearDense G t r I) (hr : 10 ≤ r) (hu : 0 < U)
    (X : Occupation d L) :
    regionVol (d := d) U I ≤ interiorVolume G U t + volumeFee G U * P G U t X := by
  have hc : I.card ≤ (F G t).card * G.q ^ d.toNat := by
    refine (Finset.card_le_card (dense_extent hi hr)).trans (Finset.card_biUnion_le.trans ?_)
    simp only [cube_card (d := d) (Nat.le_of_dvd (NeZero.pos L) G.grid.divides),
      Finset.sum_const,smul_eq_mul,le_refl]
  have hR := HubbardSurface.polaronR_pos d hu
  have hs := unit_volume_pos G hu 0
  have hsum := Finset.card_sdiff_add_card_inter (F G t) (thick G (N G t) G.M)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul,Nat.cast_pow,q_scale G hu,mul_pow,← hsum,Nat.cast_add] at h₁
  have h₂ := div_le_div_of_nonneg_right h₁ (pow_pos hR d.toNat).le
  rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_pos hR _).ne'] at h₂
  refine h₂.trans ?_
  unfold interiorVolume volumeFee
  linarith only [mul_le_mul_of_nonneg_left (boundary_volume G hu t X G.M) (pow_pos hs d.toNat).le]

end FromZero.Leaf
