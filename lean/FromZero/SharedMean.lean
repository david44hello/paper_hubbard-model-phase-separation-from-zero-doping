-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PeriodicSampling
public import FromZero.ShareMoment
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

open Spin Coherent
variable {D₀ : Setup} {m p b η : ℝ} {s : V d L}

lemma shared_mean (hz : Z.good U C ε r) (hu : 0 < U) (hl : 2 ≤ L)
    {D : ℝ} (hm : (∑ x, |localShare Z U m f x|) ≤ D * volume d U L)
    (hf : box Z U m f Finset.univ ≤ p * volume d U L) (B : SetOfSites d L) :
    (Outside.unifSiteLaw d L).mean
      (fun s => ∑ x ∈ B, localShare Z U m (moved f (multipleFour d s)) x) ≤
      p * regionVol (d := d) U B + D * regionVol (d := d) U (Leaf.strip B 4) := by
  have hn := torusSites_pos_real d (L := L)
  have hr := HubbardSurface.polaronR_pos d hu
  rw [site_mean]
  simp only [multipleFour,moved_share hz (residual_period d _) f m]
  have h := residual_sum hl B (localShare Z U m f)
  rw [share_total hz] at h
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)))
  refine (div_le_div_of_nonneg_right h' hn.le).trans_eq ?_
  unfold volume regionVol
  field_simp

lemma edge_mean_four (hu : 0 < U) (f : Ensemble d L) {D : ℝ}
    (hD : ∑ x, doublePrice U f x ≤ D * volume d U L) (B : SetOfSites d L) :
    (Outside.unifSiteLaw d L).mean (fun s => chargeEdge U (moved f (multipleFour d s)) B) ≤
      272 * (d.toNat:ℝ) * (samples d * D * regionVol (d := d) U (edgeLayer (d := d) B)) := by
  have he (s : V d L) : chargeEdge U (moved f s) B =
      272 * (d.toNat:ℝ) * ∑ x ∈ edgeLayer (d := d) B, doublePrice U f (s+x) := by
    simp only [chargeEdge,localDoublons,avg_sum,moved_double,doublePrice,← Finset.mul_sum,mul_assoc]
  simp only [he,Law.mean_scale]
  exact mul_le_mul_of_nonneg_left (sample_region hu _ (doublePrice_nn U f) hD) (by positivity)

lemma box_share_le (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (f : Ensemble d L) (m : ℝ) (B : SetOfSites d L) :
    box Z U m f B ≤ (∑ x ∈ B, localShare Z U m f x) +
      (∑ x ∈ Join.border (d := d) B, bondReserve U f x) +
      faceFactor d C * regionVol (d := d) U (Join.border (d := d) B) := by
  have h := share_cross hz hu hc he f B
  simp only [box,localShare,Finset.sum_add_distrib,regionVol,div_eq_mul_inv] at h ⊢
  linarith only [h,border_reserve U f B]

end FromZero.Patch
