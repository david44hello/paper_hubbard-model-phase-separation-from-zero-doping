-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SharpMarks
public import FromZero.NearCorners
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
variable {r : ℕ} {ψ : Vec d L} {k : ℕ}

theorem surface_holes (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hr : 10 ≤ r) (hrM : r+10 ≤ G.M) :
    ∑ z ∈ (boundaryCubes G t r).biUnion (cube G.q), realProb d X z ≤
      24 * (rhoStarConst d * G.scale U 0 ^ d.toNat) * (boundaryCubes G t r).card := by
  have hs : boundaryCubes G t r ⊆ F G t ∩ thick G (N G t) (G.M+4) := by
    intro z hz
    obtain ⟨hf,hh⟩ := Finset.mem_inter.mp (dense_band hr hrM t hz)
    obtain ⟨hc,y,hy,hzy⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_inter.mpr ⟨hf,Finset.mem_filter.mpr
      ⟨hc,y,hy,hzy.trans (Nat.mul_le_mul_right _ (by omega))⟩⟩
  refine (near_full_price hu hg hb ht hX hs).trans ?_
  have h₁ : (2:ℝ)^d.toNat ≤ 8 := by cases d <;> norm_num [Dim.toNat]
  have h₂ := Sec1.rhoStarConst_pos d
  have h₃ := unit_volume_pos G hu 0
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
    (by positivity : 0 ≤ 3 * (rhoStarConst d * G.scale U 0 ^ d.toNat))).trans_eq (by ring)

lemma surface_card (hu : 0 < U) (hr : 10 ≤ r) (hm : r+10 ≤ G.M)
    (hn : ‖ψ‖ = 1) (t : G.Record) :
    ((boundaryCubes G t r).card:ℝ) ≤
      ((2*G.M+1:ℕ):ℝ)^d.toNat * avg (d := d) ψ (P G U t) := by
  rw [← avg_times]
  exact (avg_constant hn _).symm.le.trans (avg_mono_on fun X _ =>
    (Nat.cast_le.mpr (Finset.card_le_card (dense_band hr hm t))).trans
      (boundary_volume G hu t X G.M))

lemma near_sites {T : SetOfSites d L} (hT : T ⊆ nearCubes G t) :
    T.biUnion (cube G.q) ⊆ collar G t := by
  intro x hx
  obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hc,w,hw,hzw⟩ := Finset.mem_filter.mp (hT hz)
  exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr
    ⟨hc,w,hw,hzw.trans (Nat.mul_le_mul_right _ (by omega))⟩,hxz⟩

lemma boundary_defects (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0) (ha : allowed (defects (d := d) X))
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) :
    defectCount ((boundaryCubes G t r).biUnion (cube G.q)) X ≤
      24 * (rhoStarConst d * G.scale U 0 ^ d.toNat) * (boundaryCubes G t r).card +
        4 * selected (collar G t) X := by
  have h := near_sites (boundary_near hr hm t)
  have he := (local_defect ha).trans (mul_le_mul_of_nonneg_left (selected_mono X h ha)
    (by norm_num : (0:ℝ) ≤ 4))
  unfold defectCount
  linarith only [he,surface_holes hu hg hb ht hX hr hm]

end FromZero.Leaf
