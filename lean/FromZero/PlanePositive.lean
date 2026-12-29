-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneCombined
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FromZero FromZero.Leaf FromZero.Patch FromZero.Labels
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
variable {n k : ℕ} {P : Recorded .d2 L n} {g : TJConf (V .d2 L) → ℝ}
    {fee e : ℝ}

set_option maxHeartbeats 1800000 in
theorem plane_physical_gain (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hstd : standard G U) (h₂ : 1 ≤ C₂) (hcap : 0 ≤ C)
    (hw : 0 < w) (h4 : 4*polaronR .d2 U ≤ (G.q:ℝ))
    (h21 : 21*w*polaronR .d2 U ≤ (G.q:ℝ))
    (hr : 10 ≤ r) (hrM : r+10 ≤ G.M)
    {p₁ l₁ : ℕ} [NeZero p] [NeZero p₁] (hπ : ∀ I, 0 < π.weight I → NearDense G s r I)
    (hcT : 0 < cT) (hcp : 0 < cp) (hc₀ : 0 < c₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (he : (1-δ)*ε ≤ δ/4)
    (hξ : 0 ≤ ξ) (hξ₀ : 0 ≤ ξ₀) (hf : 0 ≤ fee)
    (h₁ : 0 ≤ δ₁) (h₃ : 0 ≤ δ₂) (hrate : G.PlaneRates U b C₂ C cp cT c₀ δ₁ δ₂ e)
    (hk : k ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L k)
    (hs : s ∈ FromZero.Labels.leaves G) (ho : Supported G U b c₅ s ψ) (hn : ‖ψ‖ = 1) (t : Draw .d2 G.q)
    (hP : (filled (voidSide G s t) (pureState (d := .d2) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph 2 L) g)
    (hA : CubeBudget G.grid W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ₀ A)
    (hT : PlanarCost.Sample T p p₁ l l₁ G.q (family P g) (voidSide G s t)ᶜ K W μ δ τ η)
    (hβ : ∀ a, 0 ≤ β a) (d₀ : Sites .d2 L → ℝ) (hd₀ : ∀ a, 0 ≤ d₀ a)
    (htrace : PlanarTraceBounds G s t T K (family P g) (C₂+1) η δ₁ δ₂ β)
    (hocc : ∀ a ∈ corners .d2 L G.q,
      occupation .d2 (enlarged .d2 L G.q a) (family P g) ≤
      Heat.fiveEnergy .d2 (polaronR .d2 U) G.q (family P g) a +
        C * G.scale U 0^2)
    (hrep : Price W π T.ν
      (G.planeKeptPair s r (polaronR .d2 U) C₂ (family P g) T (voidSide G s t)ᶜ)
      (polaronR .d2 U) μ ε ξ fee) :
    let R := polaronR .d2 U
    let Z := voidSide G s t
    let F := family P g
    let B := Heat.hotCore .d2 L G.q G.M R C₂ (FromZero.Leaf.phase G s) F r
    let z := G.planeProfile K W η C₂ F (β+d₀) T Zᶜ
    9 * FromZero.unitPrice .d2 b (planeGainConstant cT cp) * area G U s ψ +
      planeEarningRate cT c₀ * (∑ a ∈ earns G s r, z a) ≤
    π.mean (PlanarCost.layerPrice p p₁ l l₁ W G.q R μ δ τ Zᶜ B F) +
      ((1/441:ℝ)/4) * (∑ a ∈ G.earning s r R C₂ F, d₀ a) +
      hotPrice G s r U C₂ F / 2 + fee + e * pairs G U s ψ + (ξ₀+ξ)*volume .d2 U L := by
  intro R Z F B z
  have hR := HubbardSurface.polaronR_pos .d2 hu
  obtain ⟨J,hJ,hpay⟩ := G.planar_layer_payment Zᶜ B hT hR hd hd' he hcT.le hξ hξ₀ hf hA hrep
  have hprice := G.planar_cold_prices hR hr ⟨hb.1,hb.2.le⟩ hcp h4 (mul_pos hw hR) h21 hπ hA (Z := Zᶜ) (F := F) hJ
  have hu' : nsq F = 1 := register_unit P hg
  have hl := original_matches (S := T) hn hP hg hT.positions
  have H : G.PlaneData s r k U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β (planeLocalShare T π A J) :=
    ⟨hu,hb,hw,hcp,hc₀,h₁,h₃,h₂,hcap,hr,hrM,hs,hstd,hk,hψ,ho,hn,hu',hβ,hT.positions,hl,
      hocc,htrace,hprice⟩
  refine (H.combined d₀ hd₀ hcT hrate).trans ?_
  rw [show vol .d2 (polaronR .d2 U) (Finset.univ : Region .d2 L) =
    volume .d2 U L by rw [GlueAverage.vol_univ]; rfl] at hpay
  unfold planeShare at hpay
  dsimp only [R,Z,F,B] at hpay ⊢
  linarith only [hpay]

end ExactHubbard.Layout
