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


lemma plane_divide_occupied {v y z : ℝ} (hv : 1 ≤ v) (hz : 0 ≤ z) (hb : 0 < b)
    (he : 1 ≤ v * y + (216 / b + 64 * (rhoStarConst .d2 * v)) * z) :
    1 / v ≤ y + planeChargeLoss b * z := by
  rw [div_le_iff₀ (zero_lt_one.trans_le hv),mul_comm, mul_add,← mul_assoc]
  refine he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hz))
  have h₁ := le_mul_of_one_le_left (by positivity : 0 ≤ 432 / b) hv
  unfold planeChargeLoss
  rw [mul_add v]
  exact add_le_add ((div_le_div_of_nonneg_right (by norm_num) hb.le).trans h₁)
    (le_of_eq (by ring))

lemma plane_occupied_ratio {s u z : ℝ} (hs : 0 < s) (hu : 0 < u)
    (he : u ≤ cp * s^1) (hz : cp / s ≤ z) :
    1 ≤ s^2 * (z / u) := by
  rw [← mul_div_assoc,le_div_iff₀ hu,one_mul]
  exact he.trans ((show cp*s^1 = s^2*(cp/s) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left hz (by positivity)))

namespace PlaneData
variable {G}
    (h : G.PlaneData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

local notation "Rₚ" => polaronR Dim.d2 U
local notation "Yₚ" => (voidSide G s t)ᶜ
local notation "Dₚ" => withinDist Dim.d2 L G.q (FromZero.Leaf.phase G s)

lemma occupied_allowance (ha : a ∈ occupied G s) :
    1 / G.scale U 0 ^ Dim.d2.toNat ≤ h.allowance a := by
  have he := occupied_reach ha
  have hc : a ∈ corners .d2 L G.q := by rw [← base_corners]; exact he.1
  have hd := G.plane_occupied_near ha
  have hR := HubbardSurface.polaronR_pos .d2 h.positive
  have hs := unit_volume_pos G h.positive 0
  have hv : 1 ≤ G.scale U 0 ^ 2 := one_le_pow₀ h.grid_ok.2.2.2.1
  change 1 / G.scale U 0 ^ 2 ≤ _
  by_cases hh : a ∈ G.planeHalo s r Rₚ C₂ F
  · exact (div_le_self zero_le_one hv).trans (h.hot_one hc hd hh)
  rw [← T.ν.mean_const (1 / G.scale U 0 ^ 2)]
  refine h.single_allowance hc hd he hh _ fun i hi => ?_
  have hcut := ((T.row i).count_loss G.grid hR h.width hc Yₚ).1
  have hn := div_nonneg (h.cold.nonnegative a hc i) h.rate.le
  refine plane_divide_occupied hv (add_nonneg (sub_nonneg.mpr hcut)
    (extra_nn h.positive h.matching h.count h.sector a i)) h.density.1 ?_
  refine occupied_price h.positive h.density h.count h.sector h.on ha h.matching hi hcut
    (mul_nonneg (pow_pos hs 2).le hn) ?_
  intro hw hy
  have htr : 1/64 ≤ weightedTrace ((T.row i).cut Yₚ) (fun x => G.grid.χ a x ^ 2) := by
    rw [G.plane_base_scale_eq,cubeOcc,mul_div_cancel₀ _ (mul_pos (Sec1.rhoStarConst_pos .d2)
      (pow_pos (div_pos (Nat.cast_pos.mpr G.grid.positive) hR) _)).ne'] at hw
    exact hw
  rw [G.plane_base_scale_eq]
  exact plane_occupied_ratio (div_pos (Nat.cast_pos.mpr G.grid.positive) hR) h.rate
    (G.planar_unit_le hR ⟨h.density.1,h.density.2.le⟩ h.cp_pos)
    ((h.cold.paid a hc (h.near_at_radius hd) hh i hi).2.2.1 htr hy)

end PlaneData

end ExactHubbard.Layout
