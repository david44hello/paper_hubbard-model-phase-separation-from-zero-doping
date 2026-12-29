-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CombinedGain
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


lemma gains_small {e : ℝ} (hu : 0 < U) (hr : 1 ≤ polaronR .d3 U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hT : 0 < cT) (hp : 0 < cp)
    (h₂ : 1 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (h₁ : 112 * chargeLoss b * regionFactor G.M (G.scale U 0) * δ₁ ≤ 1)
    (hδ : earningRate cT c₀ * (δ₂ * G.edgeCount) ≤
      FromZero.unitPrice .d3 b (gainConstant cT cp))
    (hs : 1 ≤ G.scale U 0)
    (hs' : 333000 * cT * cp * gainHotFactor C C₂ ≤ G.scale U 0)
    (hU : cT * cp * chargeLoss b ≤ e * rhoStarConst .d3 * U) :
    G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂ e := by
  let v := G.scale U 0
  have hv : 0 < v := zero_lt_one.trans_le hs
  have hx : G.shareRate U b cp ≤ cp*v^2 := by
    unfold v
    rw [G.base_scale_eq]
    exact G.unit_le hb hp
  have h₀ := mul_le_mul_of_nonneg_left hx (show 0 ≤ cT/4 by positivity)
  have hρ := Sec1.rhoStarConst_pos .d3
  have hh := zero_le_one.trans (hot_factor_one hC (zero_le_one.trans h₂))
  refine ⟨h₁,?_,?_,hδ.trans ?_⟩
  · have hl := chargeLoss_pos hb.1
    refine (mul_le_mul_of_nonneg_right h₀
      (div_nonneg (by positivity : 0 ≤ chargeLoss b * 4) (mul_pos hρ (pow_pos hv 3)).le)).trans ?_
    have h' : cT*cp*chargeLoss b ≤ e * rhoStarConst .d3 * (polaronR .d3 U^2 * U) * v :=
      hU.trans ((mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hu.le (one_le_pow₀ hr)) (mul_pos he hρ).le).trans
        (le_mul_of_one_le_right (by positivity) hs))
    rw [← mul_div_assoc,div_le_iff₀ (mul_pos hρ (pow_pos hv 3))]
    linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg v)]
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀
      (div_nonneg hh (pow_pos hv 3).le)) (by norm_num : (0:ℝ) ≤ 333000)).trans ?_
    change cT/4 * (cp*v^2) * (gainHotFactor C C₂ / v^3) * 333000 ≤ 1/4
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hv 3)]
    change 333000*cT*cp*gainHotFactor C C₂ ≤ v at hs'
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg v)]
  have hb' := hb.1
  exact le_mul_of_one_le_right (by unfold FromZero.unitPrice gainConstant; positivity) (one_le_pow₀ hs)

lemma gain_tolerances {S e : ℝ} (M : ℕ) (hM : 20 ≤ M) (hs : 1 ≤ S)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hT : 0 < cT) (hp : 0 < cp) (hc : 0 < c₀)
    (h₂ : 1 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (hhot : 333000 * cT * cp * gainHotFactor C C₂ ≤ S) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ ≤ b ∧ 0 < δ₂ ∧
      ∀ᶠ U : ℝ in atTop, ∀ {L : ℕ} [NeZero L] (G : Layout .d3 L),
      rangeOf G M G.k U S → G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂ e := by
  let a := FromZero.unitPrice .d3 b (gainConstant cT cp)
  let B := Contours.thickFactor .d3 * (M:ℝ)^3
  have hM' : 0 < M := by omega
  have hs' := zero_lt_one.trans_le hs
  have hb' := hb.1
  have hl := chargeLoss_pos hb'
  have ha : 0 < a := by unfold a FromZero.unitPrice gainConstant; positivity
  have hB : 0 < B := by unfold B Contours.thickFactor; positivity
  have hγ := earning_pos hT hc
  have hρ := Sec1.rhoStarConst_pos .d3
  let u := 112 * chargeLoss b * regionFactor M (S+1)
  have hu : 0 < u := by unfold u regionFactor Contours.thickFactor; positivity
  let x := min b (1/u)
  let y := a/(earningRate cT c₀*B)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  refine ⟨x,y,hx,min_le_left _ _,hy,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_large .d3,
    eventually_ge_atTop (cT*cp*chargeLoss b/(e*rhoStarConst .d3))] with U hU hR hpairs
  intro L inst G hg
  obtain ⟨_,hGM,_,hlo,hhi⟩ := hg
  refine G.gains_small hU hR hb hT hp h₂ hC he ?_ ?_ (hs.trans hlo)
    (hhot.trans hlo) ((div_le_iff₀' (mul_pos he hρ)).mp hpairs)
  · refine le_trans ?_ ((le_div_iff₀' hu).mp (min_le_right b (1/u)))
    rw [hGM]
    unfold u regionFactor Contours.thickFactor
    have := hs'.trans_le hlo
    gcongr
    exact le_rfl
  · unfold edgeCount
    rw [hGM]
    change earningRate cT c₀ * (y * B) ≤ a
    unfold y
    field_simp
    exact le_rfl

end ExactHubbard.Layout
