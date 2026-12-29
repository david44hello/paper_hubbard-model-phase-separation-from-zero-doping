-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NearCover
public import FromZero.PlaneEarnings
public import FromZero.PlanePair
public import FromZero.PlaneOccupied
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
variable {L p l r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {a z : Sites .d2 L} {U c₅ C : ℝ} {ψ : Vec .d2 L} {π : Law (Region .d2 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}
    {J : PlanarReplacements T} {Z : Region .d2 L}
variable {cost : Sites .d2 L → Fin T.n → ℝ}
    {K : Cells .d2 L (polaronR .d2 U) w}

variable {k : ℕ}


open FromZero.Clean
namespace PlaneData
variable {G}
    (h : G.PlaneData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h


lemma covered :
    FromZero.avg (d := .d2) ψ (P G U s) ≤ 20 * ∑ a ∈ nearCubes G s, h.allowance a := by
  rw [show (20:ℝ) = 2 + 2*(3:ℝ)^Dim.d2.toNat by norm_num [Dim.toNat]]
  refine near_cover h.normalized h.allowance (fun a ha => h.allowance_nn ?_)
    (fun _ ha => h.mixed_allowance ha) (fun _ ha => h.occupied_allowance ha)
    (fun _ ha _ hz => h.pair_allowance ha hz)
  rw [← base_corners]
  exact (Finset.mem_filter.mp ha).1

lemma total_cover :
    let R := polaronR .d2 U
    let v := G.scale U 0 ^ 2
    let p := FromZero.avg (d := .d2) ψ (P G U s)
    let D := FromZero.avg (d := .d2) ψ (selected (FromZero.Leaf.collar G s))
    let E := G.planeHeatBill s r R C₂ F
    p ≤ 20 *
      ((∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a)) / G.planeShareRate U b cp +
        planeChargeLoss b * (planeRegion G.M (G.scale U 0) * p * δ₁ + 4*D/(rhoStarConst .d2*v)) +
        planeGainHotFactor C C₂ / v * (6100*E)) := by
  intro R v p' D E
  have hsub : nearCubes G s ⊆ corners .d2 L G.q := by
    rw [← base_corners]
    exact Finset.filter_subset _ _
  have hr := HubbardSurface.polaronR_pos .d2 h.positive
  have hs := unit_volume_pos G h.positive 0
  have hd := extra_average h.positive h.matching h.count h.sector
    (Finset.Subset.refl (nearCubes G s))
  rw [Law.mean_sum] at hd
  have hc := near_count h.positive h.grid_ok h.normalized (Finset.Subset.refl (nearCubes G s))
  have he := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      G.planar_allocation_nn s r hr C₂ F a).trans (G.planar_allocation_sum s r hr h.threshold h.measured)
  have hh := h.covered
  simp only [allowance,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num))
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ =>
      T.ν.mean_nonneg (h.cold.nonnegative a ha)) h.rate.le
  · exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hc h.error₁) hd)
      (plane_chargeLoss_pos h.density.1).le
  exact mul_le_mul_of_nonneg_left he (div_nonneg
    (zero_le_one.trans (plane_hot_factor_one h.cap (zero_le_one.trans h.threshold))) (pow_pos hs 2).le)

end PlaneData

lemma plane_total_arithmetic {P S E D H L u δ V : ℝ} (hp : 0 ≤ P) (hu : 0 < u) (hl : 40*L*V*δ ≤ 1)
    (h : P ≤ 20 * (S/u + L * (V*P*δ + D) + H * (6100*E))) :
    u/40 * P ≤ S + u*L*D + u*H*6100*E := by
  have hh := mul_le_mul_of_nonneg_left h hu.le
  have he : u*(S/u) = S := mul_div_cancel₀ _ hu.ne'
  linarith only [hh,he,mul_le_mul_of_nonneg_right hl (mul_nonneg hu.le hp)]

def planeGainConstant (cT cp : ℝ) := cT * cp / 1600

def planeEarningRate (cT c₀ : ℝ) := min (cT*c₀/8) (1/48800)

lemma plane_earning_pos (hT : 0 < cT) (hc : 0 < c₀) : 0 < planeEarningRate cT c₀ :=
  lt_min (by positivity) (by norm_num)

lemma plane_gain_identity (U b cT cp : ℝ) :
    cT/4 * (G.planeShareRate U b cp/40) =
      10 * FromZero.unitPrice .d2 b (planeGainConstant cT cp) * G.scale U 0^1 := by
  unfold FromZero.unitPrice planeGainConstant planeShareRate planeUnitPrice
  rw [G.plane_base_scale_eq]
  ring

end ExactHubbard.Layout
