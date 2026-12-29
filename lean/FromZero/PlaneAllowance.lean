-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneBounds
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
open ExactHubbard.Layout (weightFactor earningFactor)
variable {L n r h : ℕ} [NeZero L] {G : Layout .d2 L}
    {t : G.Record} {P₀ : Recorded .d2 L n}
    {C C₂ b w U c : ℝ}
    {ψ : Vec .d2 L} {g : TJConf (V .d2 L) → ℝ}
    {A I : Region .d2 L} {u : Draw .d2 G.q} {π : Law (Region .d2 L)}

open Coherent.PlanarCost (planeBulk planeChange)

structure SquareSpend (M : ℕ) (s U R P Q H a e : ℝ) : Prop where
  bulk : 0 ≤ P
  change : 0 ≤ Q
  surface : 1584 * planeRegion M s / R ≤ a
  area : P * squareRate M s + Q * (planeWall M * s^2) ≤ a*s
  pair : P * (4 / (rhoStarConst .d2 * s^2)) + Q * 112 ≤ e * (R^2 * U)
  path : P * (2*s^4 / (rhoStarConst .d2 * s^2)) + Q * (2*s^4) ≤ e * (R^2 * U)
  kinetic : Q * H ≤ 1/2

lemma square_combine_costs {M : ℕ} {s U R P Q H a e v y j k X Y : ℝ}
    (hs : SquareSpend M s U R P Q H a e)
    (hv : 0 ≤ v) (hy : 0 ≤ y) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hX : X ≤ squareRate M s * v + 4 / (rhoStarConst .d2 * s^2) * y +
      2*s^4 / (rhoStarConst .d2 * s^2) * j)
    (hY : Y ≤ planeWall M * s^2 * v + 112*y +
      2*s^4*j + H*k) :
    P * X + Q * Y ≤ a * (s*v) + e * (R^2 * U * y + R^2 * U * j) + k / 2 := by
  linarith only [mul_le_mul_of_nonneg_left hX hs.bulk,mul_le_mul_of_nonneg_left hY hs.change,
    mul_le_mul_of_nonneg_right hs.area hv,mul_le_mul_of_nonneg_right hs.pair hy,
    mul_le_mul_of_nonneg_right hs.path hj,mul_le_mul_of_nonneg_right hs.kinetic hk]

lemma plane_price_nn (U C₂ : ℝ) {ι : Type} [Fintype ι] (F : Heat.Family ι .d2 L)
    (G : Layout .d2 L) (t : G.Record) (r : ℕ) :
    0 ≤ hotPrice G t r U C₂ F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Heat.fiveEnergy_nonneg ..)

theorem pay_plane {δ a e : ℝ} (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ Labels.leaves G)
    (hh : h ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hP : (filled A (pureState (d := .d2) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 2 L) g)
    (hocc : ∀ z ∈ corners .d2 L G.q, occupation .d2 (enlarged .d2 L G.q z) (family P₀ g) ≤
      1 * Heat.fiveEnergy .d2 (polaronR .d2 U) G.q (family P₀ g) z +
        C * ((G.q:ℝ)/polaronR .d2 U)^2 * nsq (family P₀ g))
    (hδ : 0 < δ)
    (hsp : SquareSpend G.M (G.scale U 0) U (polaronR .d2 U)
      (planeBulk δ (G.scale U 0) * weightFactor)
      (planeChange / G.scale U 0^2) (hotFactor .d2 C C₂) a e) :
    let F := family P₀ g
    let R := polaronR .d2 U
    let T := changesAt G t r U C₂ F
    let E := G.earning t r R C₂ F
    planeBulk δ ((G.q:ℝ)/R) * (∑ i, G.layerWeight t U (coord F i)) +
      planeChange * (∑ i, G.changedWeight R T E (coord F i)) ≤
    a * area G U t ψ + e * (pairs G U t ψ + path G U b c t ψ) + hotPrice G t r U C₂ F / 2 := by
  intro F R T E
  let s := G.scale U 0
  have he : s = (G.q:ℝ)/R := by simp [s,R,Layout.scale,Layout.sideAt,G.base]
  have h₁ := square_cost hu hg hb ht hh hψ hs hn A
  have h₂' := changed_total hu hg hb ht hh hψ hs hn hr hm h₂ hP hG hocc
  have h₃ := layer_weight_sum hu hg hn hP hG t
  have hb₁ : 0 ≤ planeBulk δ s := by
    have := SquareTJ.ReductionStep1_2D.step1ExConst2D_pos
    have := Sec1.kappaConst_pos .d2
    unfold planeBulk
    positivity
  have hc₁ : 0 ≤ planeChange := by unfold planeChange; norm_num
  rw [← he]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₃ hb₁)
    (mul_le_mul_of_nonneg_left h₂' hc₁)).trans ?_
  rw [← mul_assoc,← mul_div_assoc,← div_mul_eq_mul_div]
  simp only [area,Dim.toNat,Nat.reduceSub,pow_one]
  exact square_combine_costs (s := G.scale U 0) (M := G.M) hsp (avg_nonnegative ψ fun _ => pay_nonnegative G hu t _ _)
    (avg_nonnegative ψ (selected_nn (collar G t))) (avg_nonnegative ψ (J_nonnegative G hu b c t))
    (plane_price_nn U C₂ F G t r) h₁ le_rfl

end FromZero.Patch
