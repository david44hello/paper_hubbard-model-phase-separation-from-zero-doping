-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SurfaceVolume
public import FromZero.ConnectedPay
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours Clean HubbardCoexistence.Phys WeakExchange.Absorb
variable {d : Dim} {L : ℕ} [NeZero L] {G : Layout d L}
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}
    {r : ℕ} {ψ : Vec d L} {k : ℕ} {T : SetOfSites d L}

lemma small_or_mixed (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hx : x ∈ nearCubes G t) (hm : x ∉ mixed G t) :
    Labels.u G U X 0 x ≤ 3 := by
  obtain ⟨hc,z,hz,hxz⟩ := Finset.mem_filter.mp hx
  by_cases hn : x ∈ N G t
  · exact (few_small G hb hX (not_mixed_few G t hn hm)).trans (by norm_num)
  have hr := fringe_read hu hg ht (Finset.mem_filter.mpr
    ⟨hc,z,hz,hxz.trans (Nat.mul_le_mul_right _ (by omega))⟩)
  have hf := all_full G hu hb ht hX (Nat.zero_le _) hc hr
    (by rw [base_zero]; exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hc,hn⟩))
  exact (div_le_iff₀ (mul_pos (Sec1.rhoStarConst_pos d)
    (pow_pos (unit_volume_pos G hu 0) d.toNat))).mpr (full_count G hu hb hX (Nat.zero_le _) hc hf)

lemma near_weight (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hT : T ⊆ nearCubes G t) :
    ∑ x ∈ T, Labels.u G U X 0 x ≤ P G U t X + 3 * T.card := by
  let w (x) := if x ∈ mixed G t then 1 + Labels.u G U X 0 x else 0
  have hu₀ (x) : 0 ≤ Labels.u G U X 0 x :=
    div_nonneg (n_nonnegative G X 0 x)
      (mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) _)).le
  have h (x) (hx : x ∈ T) : Labels.u G U X 0 x ≤ w x + 3 := by
    unfold w
    split
    · linarith
    rw [zero_add]
    exact small_or_mixed hu hg hb ht hX (hT hx) (by assumption)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)]
  refine add_le_add ?_ le_rfl
  unfold w
  rw [Finset.sum_ite_mem]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun x _ _ => add_nonneg zero_le_one (hu₀ x))).trans (price_components G hu t X).1

def nearRate (d : Dim) (s B : ℝ) :=
  (2:ℝ)^d.toNat * (rhoStarConst d * s^d.toNat) * (1+3*B)

lemma near_marks (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hT : T ⊆ nearCubes G t) {B : ℝ} (hc : (T.card : ℝ) ≤ B * P G U t X) :
    ∑ z ∈ T.biUnion (cube G.q), realProb d X z ≤
      nearRate d (G.scale U 0) B * P G U t X := by
  have he : T ⊆ corners d L G.q := by
    rw [← base_corners]
    exact hT.trans (Finset.filter_subset _ _)
  have h := near_weight hu hg hb ht hX hT
  have hs := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) d.toNat)
  unfold Labels.u at h
  rw [← Finset.sum_div,div_le_iff₀ hs] at h
  have ha := (sharp_marks G X he).trans (mul_le_mul_of_nonneg_left h (by positivity))
  unfold nearRate
  linarith only [ha,mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^d.toNat) hs.le)]

theorem near_defects (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (ha : allowed (defects (d := d) X)) (hT : T ⊆ nearCubes G t)
    {B : ℝ} (hc : (T.card : ℝ) ≤ B * P G U t X) :
    defectCount (T.biUnion (cube G.q)) X ≤
      nearRate d (G.scale U 0) B * P G U t X + 4 * selected (collar G t) X := by
  have he := (local_defect ha).trans (mul_le_mul_of_nonneg_left (selected_mono X (near_sites hT) ha)
    (by norm_num : (0:ℝ) ≤ 4))
  unfold defectCount
  linarith only [he,near_marks hu hg hb ht hX hT hc]

end FromZero.Leaf
