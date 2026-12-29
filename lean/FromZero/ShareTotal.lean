-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NearCover
public import FromZero.Earnings
public import FromZero.PairAllowance
public import FromZero.OccupiedAllowance
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
open FromZero FromZero.Patch FromZero.Leaf FromZero.Labels
open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open Exterior (kept Price)
variable {L p l r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L} {t : Draw .d3 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
  {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ}
variable {a z : Sites .d3 L} {U c₅ C : ℝ} {ψ : Vec .d3 L} {π : Law (Region .d3 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ}
    {J : Replacements T} {Z : Region .d3 L}
variable {cost : Sites .d3 L → Fin T.n → ℝ}
    {K : Cells .d3 L (polaronR .d3 U) w}

variable {k : ℕ}


open FromZero.Clean
namespace SurfaceData
variable {G}
    (h : G.SurfaceData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h


lemma covered :
    FromZero.avg (d := .d3) ψ (P G U s) ≤ 56 * ∑ a ∈ nearCubes G s, h.allowance a := by
  rw [show (56:ℝ) = 2 + 2*(3:ℝ)^Dim.d3.toNat by norm_num [Dim.toNat]]
  refine near_cover h.normalized h.allowance (fun a ha => h.allowance_nn ?_)
    (fun _ ha => h.mixed_allowance ha) (fun _ ha => h.occupied_allowance ha)
    (fun _ ha _ hz => h.pair_allowance ha hz)
  rw [← base_corners]
  exact (Finset.mem_filter.mp ha).1

lemma total_cover :
    let R := polaronR .d3 U
    let v := G.scale U 0 ^ 3
    let p := FromZero.avg (d := .d3) ψ (P G U s)
    let D := FromZero.avg (d := .d3) ψ (selected (FromZero.Leaf.collar G s))
    let E := G.heatBill s r R C₂ F
    p ≤ 56 *
      ((∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a)) / G.shareRate U b cp +
        chargeLoss b * (regionFactor G.M (G.scale U 0) * p * δ₁ + 4*D/(rhoStarConst .d3*v)) +
        gainHotFactor C C₂ / v * (333000*E)) := by
  intro R v p' D E
  have hsub : nearCubes G s ⊆ corners .d3 L G.q := by
    rw [← base_corners]
    exact Finset.filter_subset _ _
  have hr := HubbardSurface.polaronR_pos .d3 h.positive
  have hs := unit_volume_pos G h.positive 0
  have hd := extra_average h.positive h.matching h.count h.sector
    (Finset.Subset.refl (nearCubes G s))
  rw [Law.mean_sum] at hd
  have hc := near_count h.positive h.grid_ok h.normalized (Finset.Subset.refl (nearCubes G s))
  have he := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      G.allocation_nn s r hr C₂ F a).trans (G.allocation_sum s r hr h.threshold h.measured)
  have hh := h.covered
  simp only [allowance,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num))
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ =>
      T.ν.mean_nonneg (h.cold.nonnegative a ha)) h.rate.le
  · exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hc h.error₁) hd)
      (chargeLoss_pos h.density.1).le
  exact mul_le_mul_of_nonneg_left he (div_nonneg
    (zero_le_one.trans (hot_factor_one h.cap (zero_le_one.trans h.threshold))) (pow_pos hs 3).le)

end SurfaceData

lemma total_arithmetic {P S E D H L u δ V : ℝ} (hp : 0 ≤ P) (hu : 0 < u) (hl : 112*L*V*δ ≤ 1)
    (h : P ≤ 56 * (S/u + L * (V*P*δ + D) + H * (333000*E))) :
    u/112 * P ≤ S + u*L*D + u*H*333000*E := by
  have hh := mul_le_mul_of_nonneg_left h hu.le
  have he : u*(S/u) = S := mul_div_cancel₀ _ hu.ne'
  linarith only [hh,he,mul_le_mul_of_nonneg_right hl (mul_nonneg hu.le hp)]

def gainConstant (cT cp : ℝ) := cT * cp / 4480

def earningRate (cT c₀ : ℝ) := min (cT*c₀/8) (1/2664000)

lemma earning_pos (hT : 0 < cT) (hc : 0 < c₀) : 0 < earningRate cT c₀ :=
  lt_min (by positivity) (by norm_num)

lemma gain_identity (U b cT cp : ℝ) :
    cT/4 * (G.shareRate U b cp/112) =
      10 * FromZero.unitPrice .d3 b (gainConstant cT cp) * G.scale U 0^2 := by
  unfold FromZero.unitPrice gainConstant shareRate unitPrice
  rw [G.base_scale_eq]
  ring

end ExactHubbard.Layout
