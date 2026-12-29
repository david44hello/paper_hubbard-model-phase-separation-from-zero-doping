-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneMeshGoal
public import FromZero.LayerArithmetic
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
open Outside (weightedKinetic weightedOccupation)
open Coherent.PlanarCost (planeBulk planeChange)
variable {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁] {W : Window}
  {a e x δ τ μ : ℝ}

omit [NeZero L] in
lemma planar_end (h : 8 ≤ x*(L:ℝ)) :
    8*(L:ℝ)/polaronR .d2 U^2 ≤ x * volume .d2 U L := by
  unfold volume torusSites
  rw [Nat.cast_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [Dim.toNat,pow_two,mul_assoc] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L)

lemma square_arithmetic {Y A D E B m H K T P X J v U : ℝ}
    (h₁ : Y+K-m+D ≤ E+B+P+X+U)
    (h₂ : P+X ≤ A+T+H/2) (h₃ : H ≤ K-m+J)
    (h₄ : B ≤ A) (h₅ : U ≤ v) :
    Y+D+H/2 ≤ E+2*A+T+J+v := by linarith only [h₁,h₂,h₃,h₄,h₅]

set_option maxHeartbeats 2200000 in
theorem square_bracket (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ Labels.leaves G)
    (hh : h ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hP : (filled (voidSide G t u) (pureState (d := .d2) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 2 L) g)
    (hocc : ∀ z ∈ corners .d2 L G.q, occupation .d2 (enlarged .d2 L G.q z) (family P₀ g) ≤
      1 * Heat.fiveEnergy .d2 (polaronR .d2 U) G.q (family P₀ g) z +
        C * ((G.q:ℝ)/polaronR .d2 U)^2 * nsq (family P₀ g))
    (hc : Layout.LayerConditions L p p₁ l l₁ G.q W (polaronR .d2 U) w (mZero .d2 U) μ δ τ)
    (hw : 0 < w) (h8 : 8 ≤ x*(L:ℝ)) (hq : 2 ≤ G.q)
    (hsp : SquareSpend G.M (G.scale U 0) U (polaronR .d2 U)
      (planeBulk δ (G.scale U 0) * weightFactor)
      (planeChange / G.scale U 0^2) (hotFactor .d2 C C₂) a e) :
    let B := voidSide G t u
    let F := family P₀ g
    let R := polaronR .d2 U
    let v := psiTildeHot G.q (Heat.hotCore .d2 L G.q G.M R C₂ (phase G t) F r)
    let π := Exterior.law hq p l (inside G t r)
    hotPrice G t r U C₂ F ≤ weightedKinetic .d2 R v F - mZero .d2 U * weightedOccupation v F +
      e * pairs G U t ψ →
    G.planeBill t r p p₁ l l₁ W R μ δ τ C₂ π B F ≤
      π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 2) (mZero .d2 U) (I ∪ B)ᶜ) +
        2*(a * area G U t ψ) + e*(pairs G U t ψ + path G U b c t ψ) +
        e*pairs G U t ψ + x*volume .d2 U L := by
  intro B F R v π hhot
  have hR := HubbardSurface.polaronR_pos .d2 hu
  have hshape : SurfaceLaw .d2 R w 10 G.q (inside G t r) π := by
    unfold π
    rw [inside_eq]
    exact Exterior.shape G.grid hc.small hc.geometry.fine_small hc.geometry.surface (phase G t) r
  have hbd := π.mean_le fun I hI => (square_area hu hg hn hr hm hw u hshape hI).trans
    (mul_le_mul_of_nonneg_right hsp.surface (costs_nonneg G hu b c t ψ).1)
  rw [Law.mean_const] at hbd
  have hr₁ := G.planar_record (C₂ := C₂) hu rfl hw hc hq hr hm u hP hG
  dsimp only at hr₁
  rw [Law.mean_add] at hr₁
  have hp := pay_plane hu hg hb ht hh hψ hs hn hr hm h₂ hP hG hocc hc.tolerance.1 hsp
  exact square_arithmetic hr₁ hp hhot hbd (planar_end h8)

end FromZero.Patch
