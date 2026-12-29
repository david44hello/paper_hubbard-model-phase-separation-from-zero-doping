-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ShareTotal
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


structure GainRates (U b C₂ C cp cT c₀ δ₁ δ₂ e : ℝ) : Prop where
  label : 112 * chargeLoss b * regionFactor G.M (G.scale U 0) * δ₁ ≤ 1
  paired : cT/4 * G.shareRate U b cp * (chargeLoss b * 4 /
    (rhoStarConst .d3 * G.scale U 0 ^ 3)) ≤ e * (polaronR .d3 U ^ 2 * U)
  hot : cT/4 * G.shareRate U b cp * (gainHotFactor C C₂ / G.scale U 0 ^ 3) * 333000 ≤ 1/4
  trace : earningRate cT c₀ * (δ₂ * G.edgeCount) ≤
    FromZero.unitPrice .d3 b (gainConstant cT cp) * G.scale U 0^2

lemma combine_gain {p m e i z u l k γ a d h y : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hcT : 0 < cT) (hγ : 0 ≤ γ)
    (hu : cT/4 * (u/112) = 10*i)
    (h₁ : u/112 * p ≤ m + u*l*d + u*k*333000*e)
    (h₂ : z ≤ a*m + 666000*e + h*p)
    (h₃ : cT/4*u*l ≤ y) (h₄ : cT/4*u*k*333000 ≤ 1/4)
    (h₅ : γ*h ≤ i) (h₆ : γ*a ≤ cT/4) (h₇ : γ ≤ 1/2664000) :
    9*i*p + γ*z ≤ cT/2*m + e/2 + y*d := by
  have h₈ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ cT/4 by positivity)
  rw [← mul_assoc,hu] at h₈
  linarith only [h₈,mul_le_mul_of_nonneg_left h₂ hγ,mul_le_mul_of_nonneg_right h₃ hd,
    mul_le_mul_of_nonneg_right h₄ he,mul_le_mul_of_nonneg_right h₅ hp,
    mul_le_mul_of_nonneg_right h₆ hm,mul_le_mul_of_nonneg_right h₇ he]

namespace SurfaceData
variable {G}
    (h : G.SurfaceData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h


set_option maxHeartbeats 1300000 in
theorem combined {e : ℝ} (hT : 0 < cT) (hrate : G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂ e) :
    let z := G.profile K W η C₂ F β T (voidSide G s t)ᶜ
    9 * FromZero.unitPrice .d3 b (gainConstant cT cp) * area G U s ψ +
      earningRate cT c₀ * (∑ a ∈ earns G s r, z a) ≤
    cT/2 * (∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a)) +
      hotPrice G s r U C₂ F / 2 + e * pairs G U s ψ := by
  intro z
  let R := polaronR .d3 U
  let d' := FromZero.avg (d := .d3) ψ (selected (FromZero.Leaf.collar G s))
  let p' := FromZero.avg (d := .d3) ψ (P G U s)
  let N := rhoStarConst .d3 * G.scale U 0 ^ 3
  have he : 0 ≤ G.heatBill s r R C₂ F := hot_price_nn U C₂ F G s r
  have hm : 0 ≤ ∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a) :=
    Finset.sum_nonneg fun a ha => T.ν.mean_nonneg (h.cold.nonnegative a ha)
  have hd : 0 ≤ d' := avg_nonnegative ψ (selected_nn _)
  have hpay : 0 ≤ p' := avg_nonnegative ψ (fun X => pay_nonnegative G h.positive s X _)
  have hy : earningRate cT c₀ * (2/c₀) ≤ cT/4 :=
    (mul_le_mul_of_nonneg_right (min_le_left (cT*c₀/8) (1/2664000)) (div_nonneg (by norm_num) h.cell.le)).trans_eq
      (by have := h.cell; field_simp; ring)
  have h₁ :
      G.shareRate U b cp / 112 * p' ≤
        (∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a)) +
        G.shareRate U b cp * (chargeLoss b * 4/N) * d' +
        G.shareRate U b cp * (gainHotFactor C C₂ / G.scale U 0 ^ 3) * 333000 *
          G.heatBill s r R C₂ F := by
    refine (total_arithmetic hpay h.rate hrate.label h.total_cover).trans_eq ?_
    unfold N d' R
    ring
  have hi : cT/4 * (G.shareRate U b cp/112) =
      10 * (FromZero.unitPrice .d3 b (gainConstant cT cp) * G.scale U 0^2) := by
    rw [G.gain_identity,mul_assoc]
  have hh := combine_gain hpay hm he hd hT (earning_pos hT h.cell).le hi
    h₁ h.earns_total hrate.paired hrate.hot hrate.trace hy (min_le_right _ _)
  change 9 * _ * (G.scale U 0^2 * p') + _ ≤ _ + G.heatBill s r R C₂ F / 2 +
    e * (R^2*U*d')
  rw [← mul_assoc (9 * _),mul_assoc (9:ℝ),← mul_assoc e]
  exact hh

end SurfaceData

end ExactHubbard.Layout
