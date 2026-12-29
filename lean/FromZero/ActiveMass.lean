-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ActiveLayer
public import FromZero.CollarDefects
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf ExactHubbard.Coherent WeakExchange.Absorb
variable {n k : ℕ} {R : Recorded d L n} {gauge : TJConf (V d L) → ℝ}
    {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c τ : ℝ}
    {a : V d L} {C₂ m δ : ℝ}

variable {T : SetOfSites d L}

lemma cutoff_total (hT : T ⊆ nearCubes G t) (B : SetOfSites d L) :
    ∑ a ∈ T, blockCount (G.grid.χ a) B ≤ ((B ∩ collar G t).card:ℝ) := by
  have hc : T ⊆ corners d L G.q := by
    rw [← base_corners]
    exact hT.trans (Finset.filter_subset _ _)
  unfold blockCount
  rw [Finset.sum_comm,← Finset.sum_subset (Finset.inter_subset_left : B ∩ collar G t ⊆ B)
    (f := fun x => ∑ a ∈ T, G.grid.χ a x ^ 2) ?_]
  · exact (Finset.sum_le_sum (s := B ∩ collar G t) fun x _ =>
      (Finset.sum_le_sum_of_subset_of_nonneg hc (f := fun a => G.grid.χ a x ^ 2)
        (fun _ _ _ => sq_nonneg _)).trans_eq (G.grid.partition x)).trans_eq (by simp)
  intro x hx hn
  refine Finset.sum_eq_zero fun a ha => ?_
  have hz : G.grid.χ a x = 0 := by_contra fun h =>
    hn (Finset.mem_inter.mpr ⟨hx,near_support (hT ha) h⟩)
  simp [hz]

lemma active_mass (hu : 0 < U) (hT : T ⊆ nearCubes G t)
    (hr : f.RecordedBy R) (hg : IsLocalGauge (torusGraph d.toNat L) gauge) :
    Outside.cubeWeight G.grid (exchangeJ U) (normShadow (family R gauge)) T ≤
      T.card + f.avg (localVacancies (collar G t)) /
        (rhoStarConst d * G.scale U 0 ^ d.toNat) := by
  let Y := family R gauge
  let N := rhoStarConst d * G.scale U 0 ^ d.toNat
  have hp : 0 < N := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) _)
  have he : occupation d (collar G t) (normShadow Y) = f.avg (localVacancies (collar G t)) := by
    rw [shadow_occ,← occupation_register]
    exact register_occupation hr hg _
  rw [← he,Outside.cubeWeight,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    shadow_nsq,register_unit R hg,mul_one]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_comm,occupation,Finset.sum_div]
  refine Finset.sum_le_sum fun η _ => ?_
  simp only [WeakExchange.Grid.occ,width_eq G U,div_mul_eq_mul_div,
    ← Finset.sum_div,← Finset.sum_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cutoff_total hT (holes η)) (sq_nonneg _)) hp.le

lemma near_count (hu : 0 < U) (hg : standard G U) (hn : ‖ψ‖ = 1)
    (hT : T ⊆ nearCubes G t) :
    (T.card:ℝ) ≤ Contours.thickFactor d * ((G.M:ℝ)+2)^d.toNat *
      G.scale U 0 ^ d.toNat * avg (d := d) ψ (P G U t) := by
  have hsub : T ⊆ fringe G t := by
    intro z hz
    obtain ⟨hc,w,hw,hzw⟩ := Finset.mem_filter.mp (hT hz)
    exact Finset.mem_filter.mpr ⟨hc,w,hw,hzw.trans (Nat.mul_le_mul_right _ (by omega))⟩
  rw [← Clean.avg_times]
  refine (avg_constant hn _).symm.le.trans (Clean.avg_mono_on fun X _ =>
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_)
  simpa only [fringe,Nat.cast_add,Nat.cast_ofNat] using
    (Contours.contour_volume G hu hg.2.2.2.1 t X (G.M+2) (by omega)).2

end FromZero.Patch
