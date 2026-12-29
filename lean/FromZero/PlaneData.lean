-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneHot
public import FromZero.PlaneCold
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

structure PlaneData (G : Layout .d2 L) (s : G.Record) (r k : ℕ) (U b c₅ C₂ C : ℝ)
    (ψ : Vec .d2 L) (F : Heat.Family ι .d2 L) (t : Draw .d2 G.q)
    {w : ℝ} (K : Cells .d2 L (polaronR .d2 U) w) (W : Window)
    (η cp c₀ δ₁ δ₂ : ℝ) (T : SpinTable .d2 L) (β : Sites .d2 L → ℝ)
    (cost : Sites .d2 L → Fin T.n → ℝ) : Prop where
  positive : 0 < U
  density : b ∈ Set.Ioo (0:ℝ) (1/8)
  width : 0 < w
  cp_pos : 0 < cp
  cell : 0 < c₀
  error₁ : 0 ≤ δ₁
  error₂ : 0 ≤ δ₂
  threshold : 1 ≤ C₂
  cap : 0 ≤ C
  radius : 10 ≤ r
  fits : r+10 ≤ G.M
  leaf : s ∈ FromZero.Labels.leaves G
  grid_ok : standard G U
  count : k ≤ torusSites .d2 L
  sector : ψ ∈ sectorH .d2 L k
  on : Supported G U b c₅ s ψ
  normalized : ‖ψ‖ = 1
  measured : nsq F = 1
  beta : ∀ a, 0 ≤ β a
  positions : ∀ u, T.avg (fun e => e.post.mean u) = ∑ i, ∑ a, u (holes a) * ‖coord F i a‖^2
  matching : Condition.Matches (original (d := .d2) ψ normalized)
    (vacanciesAfter (voidSide G s t)) T.ν (spinPost T)
  occupation : ∀ a ∈ corners .d2 L G.q, WeakExchange.occupation .d2 (enlarged .d2 L G.q a) F ≤
    Heat.fiveEnergy .d2 (polaronR .d2 U) G.q F a + C * G.scale U 0^2
  trace : G.PlanarTraceBounds s t T K F (C₂+1) η δ₁ δ₂ β
  cold : G.PlaneCold F s r K W η C₂ b cp c₀ T (voidSide G s t)ᶜ cost

def planeShareRate (U b cp : ℝ) := G.planeUnitPrice (polaronR .d2 U) b cp


def planeChargeLoss (b : ℝ) := 432 / b + 64 * rhoStarConst .d2

lemma plane_chargeLoss_ge (b : ℝ) : 432 / b ≤ planeChargeLoss b :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Sec1.rhoStarConst_pos .d2).le)

lemma plane_chargeLoss_pos (hb : 0 < b) : 0 < planeChargeLoss b :=
  lt_of_lt_of_le (by positivity : 0 < 432 / b) (plane_chargeLoss_ge b)

lemma plane_full_reach (ha : a ∈ FromZero.Labels.F G s) : inReach G s a := by
  have hc := (Finset.mem_sdiff.mp ha).1
  exact ⟨hc,a,hc,fun h => (Finset.mem_sdiff.mp ha).2 (void_nonfull h),by simp⟩

namespace PlaneData
variable {G}
    (h : G.PlaneData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

lemma rate : 0 < G.planeShareRate U b cp :=
  G.planar_unit_price_pos (HubbardSurface.polaronR_pos .d2 h.positive) h.density.1 h.cp_pos

lemma cold_loss (ha : a ∈ corners .d2 L G.q) (hf : withinDist .d2 L G.q (FromZero.Leaf.phase G s) (r-9) a)
    (hv : inReach G s a) (hn : a ∉ G.planeHalo s r (polaronR .d2 U) C₂ F) :
    let Y := (voidSide G s t)ᶜ
    let R := polaronR .d2 U
    T.avg (fun e => cubeOcc e.raw G.grid R a - cubeOcc (e.cut Y) G.grid R a) ≤ δ₁ ∧
    β a ≤ T.avg (fun e => K.badCharge η (e.cut Y) (enlarged .d2 L G.q a)) + δ₂ := by
  have he := G.planar_low_energy h.fits h.measured ha
    (withinDist_mono (by omega : r-9 ≤ r-8) hf) (G.planar_outside_lit hn)
  exact h.trace a ha hv (he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_pos (div_pos (Nat.cast_pos.mpr G.grid.positive) (HubbardSurface.polaronR_pos .d2 h.positive)) 2).le))


def partnerMean (a : Sites .d2 L) :=
  T.ν.mean (fun i => extraMean G U a (Condition.liftLaw h.matching i))

def allowance (a : Sites .d2 L) :=
  T.ν.mean (cost a) / G.planeShareRate U b cp +
    planeChargeLoss b * (δ₁ + h.partnerMean a) +
    planeGainHotFactor C C₂ / G.scale U 0 ^ 2 * G.planeAllocation s r (polaronR .d2 U) C₂ F a

lemma partner_nn (a : Sites .d2 L) : 0 ≤ h.partnerMean a :=
  T.ν.mean_nonneg fun i => extra_nn h.positive h.matching h.count h.sector a i

lemma costs (ha : a ∈ corners .d2 L G.q) :
    0 ≤ T.ν.mean (cost a) / G.planeShareRate U b cp ∧
    0 ≤ planeChargeLoss b * (δ₁ + h.partnerMean a) ∧
    0 ≤ planeGainHotFactor C C₂ / G.scale U 0 ^ 2 * G.planeAllocation s r (polaronR .d2 U) C₂ F a := by
  have hh := zero_le_one.trans (plane_hot_factor_one h.cap (zero_le_one.trans h.threshold))
  exact ⟨div_nonneg (T.ν.mean_nonneg (h.cold.nonnegative a ha)) h.rate.le,
    mul_nonneg (plane_chargeLoss_pos h.density.1).le (add_nonneg h.error₁ (h.partner_nn a)),
    mul_nonneg (div_nonneg hh (pow_pos (unit_volume_pos G h.positive _) 2).le)
      (G.planar_allocation_nn s r (HubbardSurface.polaronR_pos .d2 h.positive) C₂ F a)⟩

lemma allowance_nn (ha : a ∈ corners .d2 L G.q) : 0 ≤ h.allowance a := by
  obtain ⟨ha,hb,hc⟩ := h.costs ha
  exact add_nonneg (add_nonneg ha hb) hc

end PlaneData

end ExactHubbard.Layout
