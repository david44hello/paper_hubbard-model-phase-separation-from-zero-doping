-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MassFrame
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

lemma positive_side (hu : 0 < U) (hg : standard G U)
    (hi : i+1 ≤ G.k) :
    2 * ((G.M+2)*G.q) ≤ G.sideAt (i+1) := by
  refine le_trans ?_ (Nat.le_of_dvd (side_pos G (i+1)) (side_dvd G (by omega : 1 ≤ i+1)))
  have h₁ := hg.2.2.2.2 (by omega)
  have hp := unit_volume_pos G hu 0
  rw [scale_by_mult G U 1] at h₁
  have h₂ := le_of_mul_le_mul_right h₁ hp
  have h₃ : 2*(G.M+2) ≤ G.mult 1 := by
    have hM : 0 ≤ (G.M:ℝ) := by positivity
    exact_mod_cast (show (2:ℝ)*((G.M:ℝ)+2) ≤ G.mult 1 by linarith)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h₃

lemma deep_inside (hu : 0 < U) (hg : standard G U)
    (ht : t ∈ leaves G) (hi : i+1 ≤ G.k) (hx : x ∈ G.centers (i+1))
    (hr : G.tag t (i+1) x ≠ .none) (he : ¬ G.expanded t (i+1) x) :
    G.baseSet (i+1) x ⊆ denseCubes G t G.M := by
  intro z hz
  refine Finset.mem_sdiff.mpr ⟨(internal_full G ht hi hx hr he).2 hz,fun hh => ?_⟩
  obtain ⟨_,a,ha,hza⟩ := Finset.mem_filter.mp hh
  rw [block_membership G hi hx] at hz
  have hd := positive_side hu hg hi
  rw [add_mul] at hd
  exact (Finset.mem_filter.mp ht).2.2 _ _
    ⟨⟨hi,Nat.succ_pos _,hx,hr,he⟩,.inr
      ⟨a,ha,a,self_mem_cube G.grid.positive _,z,(Finset.mem_filter.mp hz).2,
        by rw [Whitney.torusMaxDist_comm]; omega⟩⟩

def unitMass (G : Layout d L) (U b : ℝ) :=
  (1-2*b) * rhoStarConst d * G.scale U 0 ^ d.toNat

lemma block_floor (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i) (hr : G.tag t i x ≠ .none)
    (hd : G.baseSet i x ⊆ denseCubes G t G.M) :
    ∑ a ∈ G.baseSet i x, (if a ∈ denseCubes G t G.M then unitMass G U b else 0) ≤
    ∑ a ∈ G.baseSet i x, (if a ∈ denseCubes G t G.M then n G X 0 a else 0) := by
  have hf := all_full G hu hb ht hX hi hx hr (hd.trans Finset.sdiff_subset)
  have h := factor_ne_zero G hX hi hx
  rw [hf] at h
  have hv := (full_angle_window G (U := U) (c₅ := c) (i := i)
    (v := u G U X i x) hb h).1
  have hm : Layout.margin b i ≤ 2*b :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hb.1.le
  have h₁ := (sub_le_sub_left hm (1:ℝ)).trans hv
  rw [Finset.sum_ite_mem,Finset.sum_ite_mem,Finset.inter_eq_left.mpr hd,
    ← n_subdivision,base_mass G hu hi x]
  have hp := unit_volume_pos G hu 0
  have hρ := Sec1.rhoStarConst_pos d
  refine Finset.sum_le_sum fun _ _ => ?_
  unfold unitMass
  rw [mul_assoc,mul_comm (1-2*b)]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

lemma read_floor (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i) (hr : G.tag t i x ≠ .none) :
    ∑ a ∈ G.baseSet i x, (if a ∈ denseCubes G t G.M then unitMass G U b else 0) ≤
    ∑ a ∈ G.baseSet i x, (if a ∈ denseCubes G t G.M then n G X 0 a else 0) := by
  induction i generalizing x with
  | zero =>
    by_cases h : x ∈ denseCubes G t G.M
    · exact block_floor hu hb ht hX hi hx hr (by rw [base_zero]; exact Finset.singleton_subset_iff.mpr h)
    simp [base_zero,h]
  | succ i ih =>
    by_cases he : G.expanded t (i+1) x
    · rw [decompose_children G _ hi hx,decompose_children G _ hi hx]
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
      exact ih (by omega) ha (children_read G ht hi hx he a ha ha')
    exact block_floor hu hb ht hX hi hx hr (deep_inside hu hg ht hi hx hr he)

theorem dense_marks (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0) :
    (1-2*b) * rhoStarConst d * interiorVolume G U t ≤
      ∑ a ∈ denseCubes G t G.M, n G X 0 a := by
  have h := Finset.sum_le_sum (s := G.centers G.k) fun x hx =>
    read_floor hu hg hb ht hX le_rfl hx (top_read G ht hx)
  have hs : denseCubes G t G.M ⊆ corners d L G.q := by
    rw [← base_corners]
    exact Finset.sdiff_subset.trans Finset.sdiff_subset
  rw [← decompose_corners G _ le_rfl,← decompose_corners G _ le_rfl,
    Finset.sum_ite_mem,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hs,
    Finset.sum_const,nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  unfold unitMass interiorVolume denseCubes
  ring

end FromZero.Leaf
