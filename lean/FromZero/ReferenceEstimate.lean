-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MeanReference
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

def periodicMean (d : Dim) {L : ℕ} [NeZero L] (w : V d L → ℝ) :=
  (Outside.unifSiteLaw d L).mean (fun s => w (multipleFour d s))

lemma periodic_mono {a b : V d L → ℝ} (h : ∀ s, a s ≤ b s) :
    periodicMean d a ≤ periodicMean d b :=
  Law.mean_le _ fun s _ => h (multipleFour d s)

theorem periodic_reference (hz : Z.good U C ε r) (hu : 160 ≤ U) (hl : 3 ≤ L)
    (hc : 0 < C) (he : ε ≤ 1) (hm : m ∈ Set.Icc (0:ℝ) (polaronR d U^2))
    {K : ℝ} (hK : 0 ≤ K) (hq : m * f.avg (chargeOp Finset.univ) ≤ K * volume d U L)
    (hp : p ≤ 1) (hf : box Z U m f Finset.univ ≤ p * volume d U L)
    (B : SetOfSites d L) :
    periodicMean d (fun t => box Z U m (moved f t) B + chargeEdge U (moved f t) B) ≤
      p * regionVol (d := d) U B +
      referenceCoeff d C (momentRate d C K) * boundaryVolume (d := d) U B := by
  have hu' : 0 < U := by linarith
  have hv := volume_pos d L hu'
  have ht := moment_total hz hu hl hc he hm
    (hf.trans (mul_le_of_le_one_left hv.le hp)) hq
  have h₁ : (∑ x, |localShare Z U m f x|) ≤ momentRate d C K * volume d U L :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => doublePrice_nn _ _ _))) ht
  have h₂ : (∑ x, doublePrice U f x) ≤ momentRate d C K * volume d U L :=
    le_trans (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => doublePrice_nn _ _ _)
      (by linarith only [hu] : 1 ≤ U/4)) (le_trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ht)
  have hb := (Outside.unifSiteLaw d L).mean_le fun s _ =>
    box_share_le hz hu' hc he (moved f (multipleFour d s)) m B
  rw [Law.mean_add,Law.mean_add,Law.mean_const] at hb
  have h₃ := shared_mean hz hu' (by omega) h₁ hf B
  have h₄ := reserve_mean_four hu' hl f h₂ (Join.border (d := d) B)
  have h₅ := edge_mean_four hu' f h₂ B
  have h₆ := fee_bound hu' hc (moment_rate_pos d hc hK).le B
  rw [periodicMean,Law.mean_add]
  linarith only [hb,h₃,h₄,h₅,h₆]

end FromZero.Patch
