-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneData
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


lemma plane_within_one {s : G.Record} (ha : a ∈ N G s) :
    withinDist .d2 L G.q (FromZero.Leaf.phase G s) 1 a := by
  have hc := ((in_cells G fine _).mp ha).1
  exact (within_iff s _ hc).mpr (Finset.mem_filter.mpr
    ⟨hc,a,ha,by rw [Whitney.torusMaxDist_self]; omega⟩)

lemma plane_mixed_near (ha : a ∈ mixed G s) :
    withinDist .d2 L G.q (FromZero.Leaf.phase G s) 1 a := by
  obtain ⟨hc,hx⟩ := (in_cells G (s := s) (fun m => m = .thin ∨ m = .high) _).mp ha
  refine G.plane_within_one ((in_cells G fine _).mpr ⟨hc,?_⟩)
  rcases hx with h|h
  · exact .inl h
  exact .inr (.inl h)

lemma plane_occupied_near (ha : a ∈ occupied G s) :
    withinDist .d2 L G.q (FromZero.Leaf.phase G s) 1 a := by
  obtain ⟨hc,hx⟩ := (in_cells G (s := s) (· = .low) _).mp ha
  exact G.plane_within_one ((in_cells G fine _).mpr ⟨hc,.inr (.inr (.inl hx))⟩)

lemma plane_mean_divide (T : SpinTable .d2 L) (f : Fin T.n → ℝ) (x : ℝ) :
    T.ν.mean (fun i => f i/x) = T.ν.mean f / x := by
  simp only [Law.mean,Finset.sum_div,mul_div_assoc]

namespace PlaneData
variable {G}
    (h : G.PlaneData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

local notation "Rₚ" => polaronR Dim.d2 U
local notation "Yₚ" => (voidSide G s t)ᶜ
local notation "Dₚ" => withinDist Dim.d2 L G.q (FromZero.Leaf.phase G s)

lemma hot_allowance (ha : a ∈ corners .d2 L G.q) (hd : Dₚ 1 a)
    (hh : a ∈ G.planeHalo s r Rₚ C₂ F) :
    1 + T.avg (fun e => cubeOcc e.raw G.grid Rₚ a) ≤ h.allowance a :=
  (G.plane_hot_price h.positive h.cap h.threshold h.radius h.fits h.measured ha hd hh
    h.positions (h.occupation a ha)).trans
    (le_add_of_nonneg_left (add_nonneg (h.costs ha).1 (h.costs ha).2.1))

lemma hot_one (ha : a ∈ corners .d2 L G.q) (hd : Dₚ 1 a)
    (hh : a ∈ G.planeHalo s r Rₚ C₂ F) : 1 ≤ h.allowance a :=
  (le_add_of_nonneg_right (T.ν.mean_nonneg fun i => cubeOcc_nonneg (T.row i).raw G.grid
    (HubbardSurface.polaronR_pos .d2 h.positive) a)).trans (h.hot_allowance ha hd hh)

lemma near_at_radius (hd : Dₚ 1 a) : Dₚ (r-9) a :=
  withinDist_mono (by have := h.radius; omega) hd

lemma single_allowance (ha : a ∈ corners .d2 L G.q) (hd : Dₚ 1 a)
    (he : inReach G s a) (hh : a ∉ G.planeHalo s r Rₚ C₂ F) (f : Fin T.n → ℝ)
    (hrow : ∀ i, 0 < T.ν.weight i →
      f i ≤ cost a i / G.planeShareRate U b cp + planeChargeLoss b *
        (cubeOcc (T.row i).raw G.grid Rₚ a - cubeOcc ((T.row i).cut Yₚ) G.grid Rₚ a +
         extraMean G U a (Condition.liftLaw h.matching i))) :
    T.ν.mean f ≤ h.allowance a := by
  have h₁ := T.ν.mean_le hrow
  rw [Law.mean_add,plane_mean_divide,Law.mean_scale,Law.mean_add] at h₁
  have h₂ := (h.cold_loss ha (h.near_at_radius hd) he hh).1
  exact h₁.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add h₂ le_rfl) (plane_chargeLoss_pos h.density.1).le)).trans
    (le_add_of_nonneg_right (h.costs ha).2.2))

lemma mixed_allowance (ha : a ∈ mixed G s) :
    1 + FromZero.avg (d := .d2) ψ (fun X => Labels.u G U X 0 a) ≤ h.allowance a := by
  have he := mixed_reach ha
  have hc : a ∈ corners .d2 L G.q := by rw [← base_corners]; exact he.1
  have hd := G.plane_mixed_near ha
  have hR := HubbardSurface.polaronR_pos .d2 h.positive
  rw [← measured_mean h.matching,← T.ν.mean_const 1,← Law.mean_add]
  by_cases hh : a ∈ G.planeHalo s r Rₚ C₂ F
  · refine le_trans ?_ (h.hot_allowance hc hd hh)
    conv_rhs => rw [SpinTable.avg,← T.ν.mean_const 1,← Law.mean_add]
    refine T.ν.mean_le fun i hi => add_le_add le_rfl ?_
    rw [conditional_split h.matching he U i hi]
    exact le_add_of_nonneg_right (extra_nn h.positive h.matching h.count h.sector a i)
  refine h.single_allowance hc hd he hh _ fun i hi => ?_
  have hcut := ((T.row i).count_loss G.grid hR h.width hc Yₚ).1
  refine (mixed_price h.positive h.density h.count h.sector h.on ha h.matching hi hcut
    (div_nonneg (h.cold.nonnegative a hc i) h.rate.le) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (plane_chargeLoss_ge b)
      (add_nonneg (sub_nonneg.mpr hcut) (extra_nn h.positive h.matching h.count h.sector a i))))
  intro htest
  rw [le_div_iff₀ h.rate,mul_comm]
  exact (h.cold.paid a hc (h.near_at_radius hd) hh i hi).1 htest

end PlaneData

end ExactHubbard.Layout
