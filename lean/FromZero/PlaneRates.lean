-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneCombined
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


lemma plane_gains_small {e : ℝ} (hu : 0 < U) (hr : 1 ≤ polaronR .d2 U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hT : 0 < cT) (hp : 0 < cp)
    (h₂ : 1 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (h₁ : 40 * planeChargeLoss b * planeRegion G.M (G.scale U 0) * δ₁ ≤ 1)
    (hδ : planeEarningRate cT c₀ * (δ₂ * G.planeEdgeCount) ≤
      FromZero.unitPrice .d2 b (planeGainConstant cT cp))
    (hs : 1 ≤ G.scale U 0)
    (hs' : 6100 * cT * cp * planeGainHotFactor C C₂ ≤ G.scale U 0)
    (hU : cT * cp * planeChargeLoss b ≤ e * rhoStarConst .d2 * U) :
    G.PlaneRates U b C₂ C cp cT c₀ δ₁ δ₂ e := by
  let v := G.scale U 0
  have hv : 0 < v := zero_lt_one.trans_le hs
  have hx : G.planeShareRate U b cp ≤ cp*v^1 := by
    unfold v
    rw [G.plane_base_scale_eq]
    exact G.planar_unit_le (zero_lt_one.trans_le hr) hb hp
  have h₀ := mul_le_mul_of_nonneg_left hx (show 0 ≤ cT/4 by positivity)
  have hρ := Sec1.rhoStarConst_pos .d2
  have hh := zero_le_one.trans (plane_hot_factor_one hC (zero_le_one.trans h₂))
  refine ⟨h₁,?_,?_,hδ.trans ?_⟩
  · have hl := plane_chargeLoss_pos hb.1
    refine (mul_le_mul_of_nonneg_right h₀
      (div_nonneg (by positivity : 0 ≤ planeChargeLoss b * 4) (mul_pos hρ (pow_pos hv 2)).le)).trans ?_
    have h' : cT*cp*planeChargeLoss b ≤ e * rhoStarConst .d2 * (polaronR .d2 U^2 * U) * v :=
      hU.trans ((mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hu.le (one_le_pow₀ hr)) (mul_pos he hρ).le).trans
        (le_mul_of_one_le_right (by positivity) hs))
    rw [← mul_div_assoc,div_le_iff₀ (mul_pos hρ (pow_pos hv 2))]
    linarith only [mul_le_mul_of_nonneg_right h' hv.le]
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀
      (div_nonneg hh (pow_pos hv 2).le)) (by norm_num : (0:ℝ) ≤ 6100)).trans ?_
    change cT/4 * (cp*v^1) * (planeGainHotFactor C C₂ / v^2) * 6100 ≤ 1/4
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hv 2)]
    change 6100*cT*cp*planeGainHotFactor C C₂ ≤ v at hs'
    linarith only [mul_le_mul_of_nonneg_right hs' hv.le]
  have hb' := hb.1
  exact le_mul_of_one_le_right (by unfold FromZero.unitPrice planeGainConstant; positivity) (one_le_pow₀ hs)

lemma plane_gain_tolerances {S e : ℝ} (M : ℕ) (hM : 20 ≤ M) (hs : 1 ≤ S)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hT : 0 < cT) (hp : 0 < cp) (hc : 0 < c₀)
    (h₂ : 1 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (hhot : 6100 * cT * cp * planeGainHotFactor C C₂ ≤ S) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ ≤ b ∧ 0 < δ₂ ∧
      ∀ᶠ U : ℝ in atTop, ∀ {L : ℕ} [NeZero L] (G : Layout .d2 L),
      rangeOf G M G.k U S → G.PlaneRates U b C₂ C cp cT c₀ δ₁ δ₂ e := by
  let a := FromZero.unitPrice .d2 b (planeGainConstant cT cp)
  let B := Contours.thickFactor .d2 * (M:ℝ)^2
  have hM' : 0 < M := by omega
  have hs' := zero_lt_one.trans_le hs
  have hb' := hb.1
  have hl := plane_chargeLoss_pos hb'
  have ha : 0 < a := by unfold a FromZero.unitPrice planeGainConstant; positivity
  have hB : 0 < B := by unfold B Contours.thickFactor; positivity
  have hγ := plane_earning_pos hT hc
  have hρ := Sec1.rhoStarConst_pos .d2
  let u := 40 * planeChargeLoss b * planeRegion M (S+1)
  have hu : 0 < u := by unfold u planeRegion Contours.thickFactor; positivity
  let x := min b (1/u)
  let y := a/(planeEarningRate cT c₀*B)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  refine ⟨x,y,hx,min_le_left _ _,hy,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large .d2,
    eventually_ge_atTop (cT*cp*planeChargeLoss b/(e*rhoStarConst .d2))] with U hU hR hpairs
  intro L inst G hg
  obtain ⟨_,hGM,_,hlo,hhi⟩ := hg
  refine G.plane_gains_small hU hR hb hT hp h₂ hC he ?_ ?_ (hs.trans hlo)
    (hhot.trans hlo) ((div_le_iff₀' (mul_pos he hρ)).mp hpairs)
  · refine le_trans ?_ ((le_div_iff₀' hu).mp (min_le_right b (1/u)))
    rw [hGM]
    unfold u planeRegion Contours.thickFactor
    have := hs'.trans_le hlo
    gcongr
    exact le_rfl
  · unfold planeEdgeCount
    rw [hGM]
    change planeEarningRate cT c₀ * (y * B) ≤ a
    unfold y
    field_simp
    exact le_rfl

end ExactHubbard.Layout
