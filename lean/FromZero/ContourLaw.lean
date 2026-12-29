-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SparseProfile
public import RegistryChallenge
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

def contourFactor (d : Dim) := max (thickFactor d) (overlapFactor d)

def surfaceFactor (d : Dim) (s : ℝ) :=
  overlapFactor d * zoneFactor d * 3 * rhoStarConst d * (max 1 s)^(d.toNat-1)

lemma zone_pos (d : Dim) : 0 < zoneFactor d :=
  lt_of_lt_of_le (by positivity) (factor_large d)

lemma overlap_pos (d : Dim) : 0 < overlapFactor d := by unfold overlapFactor; positivity

lemma surface_pos (d : Dim) (s : ℝ) : 0 < surfaceFactor d s := by
  have h := zone_pos d
  have h' := overlap_pos d
  have hρ := Sec1.rhoStarConst_pos d
  unfold surfaceFactor
  positivity

lemma surface_mono (d : Dim) : Monotone (surfaceFactor d) := by
  intro s t hst
  have h := zone_pos d
  have h' := overlap_pos d
  have hρ := Sec1.rhoStarConst_pos d
  unfold surfaceFactor
  gcongr

lemma scale_by_mult (G : Layout d L) (U : ℝ) (i : ℕ) :
    G.scale U i = G.mult i * G.scale U 0 := by
  rw [Layout.scale,Layout.scale,Layout.sideAt,Layout.sideAt,G.base,one_mul,
    Nat.cast_mul,mul_div_assoc]

theorem decay_payment (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : 1 ≤ G.scale U 0) (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) :
    (∑ a ∈ G.centers i, if nonfull G t i a then
      count (bare (d := d)) (defects (d := d) X) (profile G i a) else 0) ≤
      contourFactor d * (∑ x ∈ N G t, n G X 0 x) +
      surfaceFactor d (G.scale U 0) / Layout.gap b i * G.scale U i * P G U t X := by
  rw [← Finset.sum_filter]
  refine (sparse_profile_mass G hu hb ht hX hi).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sparseMass_nn G t X)) ?_
  rw [scale_by_mult G U i,surfaceFactor,max_eq_right hs,densityCap]
  have he : G.scale U 0 ^ d.toNat =
      G.scale U 0 ^ (d.toNat-1) * G.scale U 0 := by
    rw [← pow_succ,show d.toNat-1+1=d.toNat by cases d <;> decide]
  rw [he]
  exact le_of_eq (by ring)

/-- All four parts of Lemma 5.1 for the complete class of layouts.
The argument estimates nearby blocks simultaneously in a ball of
radius twenty block sides, and distant ones by the base boundary. -/
theorem contour_law : lemma_5_1 := by
  intro d
  refine ⟨1/16,areaRate d,contourFactor d,by norm_num,areaRate_pos d,
    (overlap_pos d).trans_le (le_max_right _ _),surfaceFactor d,
    surface_mono d,surface_pos d,?_⟩
  intro b hb c _ U hU L inst G hg t ht X _ hX
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt (by norm_num)⟩
  have hu : 0 < U := by linarith
  have hs := hg.2.2.2.1
  refine ⟨fun _ hi _ ha hn hv => area_payment G hu hb' ht hX hi ha hn hv,
    fun _ hi _ ha he hv => expanded_price G hu hb' ht hX hi ha he hv,?_,
    fun _ hi => decay_payment G hu hb' hs ht hX hi⟩
  intro r hr
  have hp : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have hq := unit_volume_pos G hu 0
  obtain ⟨h₁,h₂⟩ := contour_volume G hu hs t X r hr
  have hle : thickFactor d ≤ contourFactor d := le_max_left _ _
  constructor
  · refine h₁.trans ?_
    gcongr
  refine h₂.trans ?_
  gcongr

end FromZero.Contours
