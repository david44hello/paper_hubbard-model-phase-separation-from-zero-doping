-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneTotal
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
  {n : ℕ} {F : Heat.Family (Fin n) .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {a z : Sites .d2 L} {U c₅ C : ℝ} {ψ : Vec .d2 L} {π : Law (Region .d2 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}
    {J : PlanarReplacements T} {Z : Region .d2 L}
variable {cost : Sites .d2 L → Fin T.n → ℝ}
    {K : Cells .d2 L (polaronR .d2 U) w}

variable {k : ℕ}


structure PlaneRates (U b C₂ C cp cT c₀ δ₁ δ₂ e : ℝ) : Prop where
  label : 40 * planeChargeLoss b * planeRegion G.M (G.scale U 0) * δ₁ ≤ 1
  paired : cT/4 * G.planeShareRate U b cp * (planeChargeLoss b * 4 /
    (rhoStarConst .d2 * G.scale U 0 ^ 2)) ≤ e * (polaronR .d2 U ^ 2 * U)
  hot : cT/4 * G.planeShareRate U b cp * (planeGainHotFactor C C₂ / G.scale U 0 ^ 2) * 6100 ≤ 1/4
  trace : planeEarningRate cT c₀ * (δ₂ * G.planeEdgeCount) ≤
    FromZero.unitPrice .d2 b (planeGainConstant cT cp) * G.scale U 0^1

lemma plane_combine_gain {p m e i z u l k γ a d h y : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hcT : 0 < cT) (hγ : 0 ≤ γ)
    (hu : cT/4 * (u/40) = 10*i)
    (h₁ : u/40 * p ≤ m + u*l*d + u*k*6100*e)
    (h₂ : z ≤ a*m + 12200*e + h*p)
    (h₃ : cT/4*u*l ≤ y) (h₄ : cT/4*u*k*6100 ≤ 1/4)
    (h₅ : γ*h ≤ i) (h₆ : γ*a ≤ cT/4) (h₇ : γ ≤ 1/48800) :
    9*i*p + γ*z ≤ cT/2*m + e/2 + y*d := by
  have h₈ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ cT/4 by positivity)
  rw [← mul_assoc,hu] at h₈
  linarith only [h₈,mul_le_mul_of_nonneg_left h₂ hγ,mul_le_mul_of_nonneg_right h₃ hd,
    mul_le_mul_of_nonneg_right h₄ he,mul_le_mul_of_nonneg_right h₅ hp,
    mul_le_mul_of_nonneg_right h₆ hm,mul_le_mul_of_nonneg_right h₇ he]

namespace PlaneData
variable {G}
    (h : G.PlaneData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h


set_option maxHeartbeats 1300000 in
theorem combined {e : ℝ} (d₀ : Sites .d2 L → ℝ) (hd₀ : ∀ a, 0 ≤ d₀ a) (hT : 0 < cT) (hrate : G.PlaneRates U b C₂ C cp cT c₀ δ₁ δ₂ e) :
    let z := G.planeProfile K W η C₂ F (β+d₀) T (voidSide G s t)ᶜ
    9 * FromZero.unitPrice .d2 b (planeGainConstant cT cp) * area G U s ψ +
      planeEarningRate cT c₀ * (∑ a ∈ earns G s r, z a) ≤
    cT/2 * (∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a)) +
      hotPrice G s r U C₂ F / 2 + e * pairs G U s ψ +
      ((1/441:ℝ)/4) * (∑ a ∈ G.earning s r (polaronR .d2 U) C₂ F, d₀ a) := by
  intro z
  let R := polaronR .d2 U
  let d' := FromZero.avg (d := .d2) ψ (selected (FromZero.Leaf.collar G s))
  let p' := FromZero.avg (d := .d2) ψ (P G U s)
  let N := rhoStarConst .d2 * G.scale U 0 ^ 2
  have he : 0 ≤ G.planeHeatBill s r R C₂ F := plane_price_nn U C₂ F G s r
  have hm : 0 ≤ ∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a) :=
    Finset.sum_nonneg fun a ha => T.ν.mean_nonneg (h.cold.nonnegative a ha)
  have hd : 0 ≤ d' := avg_nonnegative ψ (selected_nn _)
  have hpay : 0 ≤ p' := avg_nonnegative ψ (fun X => pay_nonnegative G h.positive s X _)
  have hy : planeEarningRate cT c₀ * (2/c₀) ≤ cT/4 :=
    (mul_le_mul_of_nonneg_right (min_le_left (cT*c₀/8) (1/48800)) (div_nonneg (by norm_num) h.cell.le)).trans_eq
      (by have := h.cell; field_simp; ring)
  have h₁ :
      G.planeShareRate U b cp / 40 * p' ≤
        (∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a)) +
        G.planeShareRate U b cp * (planeChargeLoss b * 4/N) * d' +
        G.planeShareRate U b cp * (planeGainHotFactor C C₂ / G.scale U 0 ^ 2) * 6100 *
          G.planeHeatBill s r R C₂ F := by
    refine (plane_total_arithmetic hpay h.rate hrate.label h.total_cover).trans_eq ?_
    unfold N d' R
    ring
  have hi : cT/4 * (G.planeShareRate U b cp/40) =
      10 * (FromZero.unitPrice .d2 b (planeGainConstant cT cp) * G.scale U 0^1) := by
    rw [G.plane_gain_identity,mul_assoc]
  have hh := plane_combine_gain hpay hm he hd hT (plane_earning_pos hT h.cell).le hi
    h₁ (sub_le_iff_le_add.mpr (h.earns_total d₀ hd₀)) hrate.paired hrate.hot hrate.trace hy (min_le_right _ _)
  let M := ∑ a ∈ G.earning s r R C₂ F, d₀ a
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ => hd₀ a
  have hde : planeEarningRate cT c₀ ≤ (1/441:ℝ)/4 :=
    (min_le_right _ (1/48800:ℝ)).trans (by norm_num)
  change 9 * _ * (G.scale U 0^1 * p') + _ ≤ _ + G.planeHeatBill s r R C₂ F / 2 +
    e * (R^2*U*d') + ((1/441:ℝ)/4) * M
  have hde' := mul_le_mul_of_nonneg_right hde hM
  dsimp only [R,z,M] at hh hde' ⊢
  linarith only [hh,hde']

end PlaneData

end ExactHubbard.Layout
