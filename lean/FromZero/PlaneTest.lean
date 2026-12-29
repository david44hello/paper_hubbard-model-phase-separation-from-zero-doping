-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.WideMeasures
public import ExactHubbard.WidePay
public import FromZero.PlaneNear
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open Join Restore FromZero.Patch
def AtSum (L l q kc : ℕ) [NeZero L] (hq : 2 ≤ q)
    (D₀ : FromZero.Setup) (R w ς ζ θ a c b δμ : ℝ) : Prop :=
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    2*q < L → 1 ≤ R → (l:ℝ) ≤ R →
    10*w*R ≤ (gap R w:ℝ) → (gap R w:ℝ) ≤ 11*w*R →
    8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3 →
    ∀ S_O : Region .d2 L, S_O ⊆ corners .d2 L q →
    let O := S_O.biUnion (cube q)
    let ρ := Exterior.law hq p l O
    (∀ z : GlueAverage.Draw .d2 L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) →
    ∀ {U m p₀ : ℝ} {Z : FromZero.Potential .d2 L}, FromZero.Patch.TrialData D₀ Z U m p₀ → 300000 ≤ U →
    ∀ (v : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) v →
      R = polaronR .d2 U →
    let μ := FromZero.Patch.adjusted .d2 D₀ U m
    |μ - kappaConst .d2| ≤ δμ →
    ∀ {M δ W₀ : ℝ}, 0 ≤ M → 0 ≤ δ → 0 ≤ W₀ →
      seaBulkDefect .d2 L R μ + 2*(D₀.C/U) + p₀ ≤ M →
    ∀ {n n' : ℕ} {X Y : Ensemble .d2 L} {ψ : Recorded .d2 L n} {φ : Recorded .d2 L n'},
      X.RecordedBy ψ → SectorMixture (projectedFamily ψ v) → Y.RecordedBy φ →
    ∀ {a' : V .d2 L → Occupation .d2 L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := .d2) t (a' t)),
    ReferenceBound Z U m p₀ δ W₀ Y →
    -p₀ * ρ.mean (vol .d2 R) - δ * volume .d2 U L ≤
      ρ.mean (denseSide Z U m X) +
      samples .d2 * drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c b
        (projectedFamily ψ v)
        (fun t => projectedFamily (movedRecord (numbered φ) (hu t)) v) +
      (walls .d2 D₀.C₀ W₀ / R + M * shellCoeff .d2 * w) * area q R O


def surfaceHead (C₁ : ℝ) := samples .d2 * (C₁+1)
def surfaceTail (Cw : ℝ) := samples .d2 * Cw

lemma sample_one : 1 ≤ samples .d2 := by
  unfold samples
  exact_mod_cast (show 1 ≤ Fintype.card (ExactHubbard.Draw .d2 4) from Fintype.card_pos)

lemma surface_head_one {C₁ : ℝ} (h : 1 ≤ C₁) : 1 ≤ surfaceHead C₁ :=
  one_le_mul_of_one_le_of_one_le sample_one (by linarith)

lemma surface_tail_nn {Cw : ℝ} (h : 0 ≤ Cw) : 0 ≤ surfaceTail Cw :=
  mul_nonneg (zero_le_one.trans sample_one) h

lemma price_scale {s z T E C₁ Cw v : ℝ} (hv : 2*Cw*v ≤ 1/w) (hw : 0 < w)
    (hs : 0 ≤ s) (hz : 0 ≤ z) (he : 0 ≤ E) (hb : 0 ≤ b) :
    samples .d2 * ((C₁/w+C₁*(12*b)+Cw*v+Cw*v)*s*z + C₁/s * E + Cw/s * T) ≤
      (surfaceHead C₁/w + surfaceHead C₁*(12*b)+1/w)*s*z +
      surfaceHead C₁/s * E + surfaceTail Cw/s * T := by
  have h := zero_le_one.trans sample_one
  have h₁ : samples .d2 * (C₁/w+C₁*(12*b)+Cw*v+Cw*v) ≤
      surfaceHead C₁/w + surfaceHead C₁*(12*b)+1/w := by
    have hx := mul_le_mul_of_nonneg_left hv h
    have hw' := one_div_pos.mpr hw
    unfold surfaceHead
    simp only [div_eq_mul_inv] at hx hw' ⊢
    linarith only [hx,hw',mul_nonneg h hb]
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (show samples .d2*C₁ ≤ surfaceHead C₁ by unfold surfaceHead; linarith only [h]) hs) he
  simp only [surfaceTail,div_eq_mul_inv] at h₂ ⊢
  simp only [div_eq_mul_inv] at h₁
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hs) hz,h₂]

theorem interface_le {C₁ Cw v : ℝ} (hv : 2*Cw*v ≤ 1/w)
    (hR : 0 < R) (hw : 0 < w) (hb : 0 ≤ b) (W : Window) (K : Cells .d2 L R w) (f : Family (Fin n) L) :
    let s := (q:ℝ)/R
    let X := surfaceCubes .d2 q O
    samples .d2 * ((C₁/w+C₁*(12*b)+Cw*v+Cw*v)*s*(X.card:ℝ) +
      C₁/s * (∑ i ∈ X, labelEmpty p l q K τ η f i) +
      Cw/s * (∑ i ∈ X, min (gamma p p₁ l l₁ q W K τ η C₂ f i) (s^2))) ≤
    interfaceCost p p₁ l l₁ q W K (surfaceHead C₁) (surfaceTail Cw) C₂ b τ η O f := by
  intro s X
  exact price_scale hv hw (div_nonneg (Nat.cast_nonneg _) hR.le) (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => labelEmpty_nonneg ..) hb

end PlanarCost

end ExactHubbard.Coherent
