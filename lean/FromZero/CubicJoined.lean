-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.InterfacePrice
public import FromZero.CubicNear
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface FixedU.Marginal

def joinArea (C C₀ C₂ ς B : ℝ) :=
  samples .d3 * (Layout.leadingEdge C₀ C₂ ς * (1+B)) + Layout.referenceEdge C ς

def joinPrice (C₀ C₂ w ς ζ η H : ℝ) :=
  samples .d3 * (Layout.leadingEdge C₀ C₂ ς * H * 3^Dim.d3.toNat +
    Layout.sideCharge C₀ w ς ζ η)

lemma collar_le {d : Dim} {L r : ℕ} [NeZero L] (G : Layout d L) (t : G.Record)
    {U w b A B c K : ℝ} (hu : 0 < U) (ha : A * (1/w+b) ≤ c) (hb : B ≤ K)
    (z : V d L → ℝ) (hz : ∀ a, 0 ≤ z a) :
    collarPayment d ((G.q:ℝ)/polaronR d U) w b A B (boundaryCubes G t r) z ≤
      chargePrice G t r U c K z := by
  have hs := unit_volume_pos G hu 0
  rw [collarPayment,chargePrice,← show G.scale U 0 = (G.q:ℝ)/polaronR d U by
    simp [Layout.scale,Layout.sideAt,G.base]]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity))
    (by positivity)) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hs.le)
      (Finset.sum_nonneg fun _ _ => hz _))

set_option maxHeartbeats 1800000 in
/-- The same spin table and the same profile work for all choices
of the dense radius. Only the random surface varies. -/
theorem cubic_joined :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧
    ∀ {L j n r h : ℕ} [NeZero L] (G : Layout .d3 L)
      {t : G.Record} {D₀ : Setup} {P₀ : Recorded .d3 L n}
      {C C₂ b w ς ζ τ η δ U m x c μ ε α K : ℝ} {Z : Potential .d3 L}
      {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ} {W : Window} {T : SpinTable .d3 L},
    TrialData D₀ Z U m (pressure .d3 U b m+x) → 0 ≤ x → 0 ≤ δ →
    ∀ (hq : 2 ≤ G.q) (hτ : 0 < τ),
    PhysicalComparison D₀ Z U m b C C₂ w ς ζ η x hτ hq →
    h ≤ torusSites .d3 L → ψ ∈ sectorH .d3 L h → ∀ hn : ‖ψ‖ = 1,
    standard G U → affordable G D₀ U δ → 10 ≤ r → r+10 ≤ G.M →
    IsLocalGauge (torusGraph 3 L) g →
    ∀ (u : Draw .d3 G.q) (hp : CellParams L j (Exterior.side (polaronR .d3 U))),
    8*Exterior.side (polaronR .d3 U) ≤ G.q →
    ∀ D : Cells .d3 L (polaronR .d3 U) w, D.k ∣ G.q → D.offset = 0 →
    let f := filled (voidSide G t u) (pureState (d := .d3) ψ hn)
    let F := family P₀ g
    let Y := (voidSide G t u)ᶜ
    f.RecordedBy P₀ → T.Realizes G hp hτ Y F D W μ ε η →
    b ∈ Set.Ioo (0:ℝ) (1/8) → t ∈ Labels.leaves G → Supported G U b c t ψ →
    1 ≤ w → w ≤ 3*G.scale U 0 → 0 < η → 2*η ≤ b →
    joinArea C D₀.C₀ C₂ ς B * (1/w+b) ≤ priceTarget .d3 b α / 2 →
    joinPrice D₀.C₀ C₂ w ς ζ η H ≤ K / 2 →
    let R := polaronR .d3 U
    let π := Exterior.law hq j (Exterior.side R) (inside G t r)
    let hv := validCellParams_iff_cellParams.mpr hp
    let z := G.profile D W η C₂ F (recordBeta hv hτ G.q D η F) T Y
    0 ≤ π.mean (denseNet Z U m (pressure .d3 U b m) f) +
      chargePrice G t r U (priceTarget .d3 b α) K z / 2 +
      δ * pairs G U t ψ + x * volume .d3 U L := by
  obtain ⟨B,H,hB,hH,hcost⟩ := Layout.interface_price
  refine ⟨B,H,hB,hH,?_⟩
  intro L j n r h inst G t D₀ P₀ C C₂ b w ς ζ τ η δ U m x c μ ε α K Z ψ g W T
    hf hx hδ hq hτ hc hh hψ hn hstd ha hr hm hg u hp hlq D hd hoff f F Y hP hT hb ht hs
    hw hw3 hη hηb hwall hside R π hv z
  have hu : 0 < U := by linarith only [D₀.hu,hf.applies.1]
  have hR := HubbardSurface.polaronR_pos .d3 hu
  have hmatch := original_matches (S := T) hn hP hg hT.positions
  have hfull := G.boundary_full hu hstd hb ht hs hh hψ hn u hmatch hr hm
  have he := cubic_near G hf hx hδ hq hτ hc hh hψ hn ha hr hm hg u hp hlq D hd hoff hP
  rw [show G.scale U 0 = (G.q:ℝ) / polaronR .d3 U by
    simp [Layout.scale,Layout.sideAt,G.base]] at hw3
  have hp₁ := hcost (C := C) (C₀ := D₀.C₀) (C₂ := C₂) (ς := ς) (ζ := ζ)
    G hp hτ hT hfull hR hw hw3 hb.1.le hη hηb
  have hz (a) : 0 ≤ z a := (G.profile_bounds hR (recordBeta_nonneg hv hτ G.q D η F) a).1
  have hp₂ := collar_le (r := r) G t hu hwall hside z hz
  rw [show chargePrice G t r U (priceTarget .d3 b α) K z / 2 =
    chargePrice G t r U (priceTarget .d3 b α / 2) (K / 2) z by unfold chargePrice; ring]
  exact he.trans (add_le_add (add_le_add (add_le_add le_rfl (hp₁.trans hp₂)) le_rfl) le_rfl)

end FromZero.Patch
