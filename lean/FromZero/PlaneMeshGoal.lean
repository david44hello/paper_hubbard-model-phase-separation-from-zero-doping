-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlanePositive
public import FromZero.PlaneInterface
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FromZero FromZero.Leaf FromZero.Patch FromZero.Labels
open HubbardCoexistence.Phys Join Restore Coherent Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
open FixedU.Marginal

variable {L n : ℕ} [NeZero L] (G : Layout .d2 L) {b w R U : ℝ}

lemma planar_cost_pair {L : ℕ} [NeZero L] {r : ℕ} (G : Layout .d2 L) (s : G.Record)
    {a a' k k' k₀ c : ℝ} (hu : 0 < U) (z : Sites .d2 L → ℝ) (hz : ∀ x, 0 ≤ z x)
    (hw : (a+a') * (1/w+b) ≤ priceTarget .d2 b c) (hk : k+k' ≤ k₀) :
    collarPayment .d2 ((G.q:ℝ)/polaronR .d2 U) w b a k (boundaryCubes G s r) z +
    collarPayment .d2 ((G.q:ℝ)/polaronR .d2 U) w b a' k' (boundaryCubes G s r) z ≤
    chargePrice G s r U (priceTarget .d2 b c) k₀ z := by
  have hs := unit_volume_pos G hu 0
  rw [← G.plane_base_scale_eq]
  unfold collarPayment chargePrice
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (pow_pos hs (Dim.d2.toNat-1)).le) (Nat.cast_nonneg (α := ℝ) (boundaryCubes G s r).card)
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hs.le)
    (Finset.sum_nonneg (s := boundaryCubes G s r) fun x _ => hz x)
  rw [add_div] at h₂
  linarith only [h₁,h₂]

lemma planar_collar_nonnegative {a k : ℝ} (hw : 0 < w) (hb : 0 < b) (hR : 0 < R)
    (ha : 0 ≤ a) (hk : 0 ≤ k) {z : Sites .d2 L → ℝ} (hz : ∀ x, 0 ≤ z x)
    (S : Region .d2 L) :
    0 ≤ collarPayment .d2 ((G.q:ℝ)/R) w b a k S z := by
  have := Finset.sum_nonneg (s := S) fun x _ => hz x
  unfold collarPayment
  positivity


def planeBill (s : G.Record) (r : ℕ) (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (W : Window) (R μ δ τ C₂ : ℝ) (π : Law (Region .d2 L)) (B : Region .d2 L)
    (F : Heat.Family (Fin n) .d2 L) :=
  let A := Heat.hotCore .d2 L G.q G.M R C₂ (FromZero.Leaf.phase G s) F r
  π.mean (layerPrice p p₁ l l₁ W G.q R μ δ τ Bᶜ A F) +
    ((1/441:ℝ)/4) * (∑ Q ∈ G.earning s r R C₂ F, familyExcess p₁ l₁ G.q W R F Q) +
    G.planeHeatBill s r R C₂ F / 2

def PlanarMesh (W : Window) (C₁ Cw C₂ U b c c₅ η μ δ τ x k γ : ℝ)
    (hq : 2 ≤ G.q) (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (D : Cells .d2 L (polaronR .d2 U) w) : Prop :=
  ∀ h ≤ torusSites .d2 L, ∀ s ∈ FromZero.Labels.leaves G, ∀ ψ ∈ sectorH .d2 L h,
    Supported G U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d2 G.q,
  ∀ {n : ℕ} {P : Recorded .d2 L n} {g : TJConf (V .d2 L) → ℝ},
  (filled (voidSide G s t) (pureState (d := .d2) ψ hn)).RecordedBy P →
  IsLocalGauge (torusGraph 2 L) g →
  ∃ z : V .d2 L → ℝ, (∀ a, 0 ≤ z a) ∧ (∀ a ∈ eligible G s, z a ≤ 2 * G.scale U 0 ^ 2) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M →
    let R := polaronR .d2 U
    let O := inside G s r
    let π := Exterior.law hq p l O
    let B := voidSide G s t
    let F := family P g
    9 * FromZero.unitPrice .d2 b c * area G U s ψ +
      γ * (∑ a ∈ earns G s r, z a) +
      PlanarCost.interfaceCost p p₁ l l₁ G.q W D C₁ Cw C₂ b τ η O F ≤
    G.planeBill s r p p₁ l l₁ W R μ δ τ C₂ π B F +
      chargePrice G s r U (priceTarget .d2 b c) k z +
      priceSlack .d2 b c / 16 * pairs G U s ψ + x * volume .d2 U L

lemma add_plane_prices {x a b c d d' e f i j : ℝ}
    (h : a+b ≤ c+d+i+e+f) (hi : x ≤ j) (hj : i+j ≤ d') :
    a+b+x ≤ c+d+d'+e+f := by
  linarith only [h,hi,hj]

end ExactHubbard.Layout
