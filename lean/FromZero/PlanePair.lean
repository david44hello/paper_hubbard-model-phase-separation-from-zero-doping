-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneSingle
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

namespace PlaneData
variable {G}
    (h : G.PlaneData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

local notation "Rₚ" => polaronR Dim.d2 U
local notation "Yₚ" => (voidSide G s t)ᶜ
local notation "Dₚ" => withinDist Dim.d2 L G.q (FromZero.Leaf.phase G s)

lemma pair_allowance (ha : a ∈ FromZero.Labels.F G s) (hz : z ∈ few G s)
    (hd : torusMaxDist a z ≤ G.q) :
    1 ≤ h.allowance a + h.allowance z := by
  obtain ⟨hz',hf⟩ := near_pair ha hz hd
  have he := G.plane_full_reach ha
  have hc : a ∈ corners .d2 L G.q := by rw [← base_corners]; exact he.1
  have hzc : z ∈ corners .d2 L G.q := by rw [← base_corners]; exact hz'.1
  have h₁ := (within_iff s 1 he.1).mpr (Finset.mem_inter.mp hf).2
  by_cases hh : a ∈ G.planeHalo s r Rₚ C₂ F
  · exact (h.hot_one hc h₁ hh).trans (le_add_of_nonneg_right (h.allowance_nn hzc))
  have hR := HubbardSurface.polaronR_pos .d2 h.positive
  have hlo := (h.cold_loss hc (h.near_at_radius h₁) he hh).1
  have hmean := planar_constant_mean_le (p := T.ν) fun i hi =>
    adjacent_price h.positive h.grid_ok h.density h.leaf h.count h.sector h.on ha hz hd
      h.matching hi ((T.row i).count_loss G.grid hR h.width hc Yₚ).1
      ((T.row i).count_loss G.grid hR h.width hzc Yₚ).1
      (div_nonneg (add_nonneg (h.cold.nonnegative a hc i) (h.cold.nonnegative z hzc i)) h.rate.le)
      (fun h₁' h₂' => (le_div_iff₀ h.rate).mpr (by
        rw [one_mul]
        exact (h.cold.paid a hc (h.near_at_radius h₁) hh i hi).2.1 z hzc hd h₁' h₂'))
  rw [Law.mean_add,plane_mean_divide,Law.mean_add,add_div,Law.mean_scale,Law.mean_add] at hmean
  have hb := h.density.1
  have hem : 216/b ≤ planeChargeLoss b :=
    (div_le_div_of_nonneg_right (by norm_num : (216:ℝ) ≤ 432) hb.le).trans (plane_chargeLoss_ge b)
  have hh' := mul_le_mul hem (add_le_add hlo (le_refl (h.partnerMean z)))
    (add_nonneg (T.ν.mean_nonneg fun i => sub_nonneg.mpr
      ((T.row i).count_loss G.grid hR h.width hc Yₚ).1) (h.partner_nn z))
    (plane_chargeLoss_pos hb).le
  have he₁ := hmean.trans (add_le_add le_rfl hh')
  unfold allowance
  linarith only [he₁,(h.costs hc).2.1,(h.costs hc).2.2,(h.costs hzc).2.2]

end PlaneData

end ExactHubbard.Layout
