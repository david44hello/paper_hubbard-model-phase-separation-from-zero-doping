-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CubicJoined
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface FixedU.Marginal
variable {L j n r h : ℕ} [NeZero L] (G : Layout .d3 L)
    {t : G.Record} {D₀ : Setup} {P₀ : Recorded .d3 L n}
    {C C₂ b w ς ζ τ η δ U m x c μ ε α K γ : ℝ} {Z : Potential .d3 L}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ} {W : Window} {T : SpinTable .d3 L}

lemma surface_select (hu : 0 < U) (hb : 0 < b) (hα : 0 < α)
    (f : Ensemble .d3 L) (A : Region .d3 L) (v : V .d3 L → ℝ)
    (π : Law (Region .d3 L)) (hi : ∀ I, 0 < π.weight I → NearDense G t r I)
    (hD : 0 ≤ π.mean (denseNet Z U m (pressure .d3 U b m) f) +
      chargePrice G t r U (priceTarget .d3 b α) K v / 2 +
      priceSlack .d3 b α / 4 * pairs G U t ψ + x / 2 * volume .d3 U L)
    (hY : 7 * unitPrice .d3 b α * area G U t ψ + γ * ∑ a ∈ earns G t r, v a ≤
      π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ) +
        chargePrice G t r U (priceTarget .d3 b α) K v / 2 +
        priceSlack .d3 b α / 4 * (pairs G U t ψ + path G U b c t ψ) +
        x / 2 * volume .d3 U L) :
    ∃ I : Region .d3 L, NearDense G t r I ∧
      7 * unitPrice .d3 b α * area G U t ψ + γ * ∑ a ∈ earns G t r, v a ≤
      box Z U m f I + pressure .d3 U b m * regionVol (d := .d3) U I +
      projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ +
      chargePrice G t r U (priceTarget .d3 b α) K v +
      priceSlack .d3 b α / 2 * (pairs G U t ψ + path G U b c t ψ) + x * volume .d3 U L := by
  let E := denseNet Z U m (pressure .d3 U b m) f
  let F := fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ
  obtain ⟨I,hI,hv⟩ := TruncatedPair.Law.exists_le_mean π (fun I => -(E I + F I))
  have he : π.mean E + π.mean F ≤ E I + F I := by
    simp only [Law.mean,mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff,
      mul_add,Finset.sum_add_distrib] at hv ⊢
    exact hv
  refine ⟨I,hi I hI,?_⟩
  have hp := mul_nonneg (slack_pos .d3 hb hα).le (costs_nonneg G hu b c t ψ).2.1
  dsimp only [E,F,denseNet] at he hD
  linarith only [he,hD,hY,hp]

/-- Remaining layer estimate, with the comparison recorded at every
radius and with the spin distribution and grid fixed beforehand. -/
def CollarGain (U b c α K γ x C₂ τ μ ε η : ℝ) (W : Window)
    (hq : 2 ≤ G.q) (hp : CellParams L j (Exterior.side (polaronR .d3 U))) (hτ : 0 < τ)
    (D : Cells .d3 L (polaronR .d3 U) w) :=
  ∀ h ≤ torusSites .d3 L, ∀ t ∈ Labels.leaves G, ∀ ψ ∈ sectorH .d3 L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1, ∀ u : Draw .d3 G.q,
    let A := voidSide G t u
    let f := filled A (pureState (d := .d3) ψ hn)
    ∀ n : ℕ, ∀ P₀ : Recorded .d3 L n, f.RecordedBy P₀ →
      ∀ g : TJConf (V .d3 L) → ℝ, IsLocalGauge (torusGraph 3 L) g →
    let F := family P₀ g
    ∀ T : SpinTable .d3 L, T.Realizes G hp hτ Aᶜ F D W μ ε η →
    let R := polaronR .d3 U
    let hv := validCellParams_iff_cellParams.mpr hp
    let z := G.profile D W η C₂ F (recordBeta hv hτ G.q D η F) T Aᶜ
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M →
      let π := Exterior.law hq j (Exterior.side R) (inside G t r)
      7 * unitPrice .d3 b α * area G U t ψ + γ * ∑ a ∈ earns G t r, z a ≤
        π.mean (fun I => projectedEnergy P₀ U (exchangeDensity 3) (mZero .d3 U) (I ∪ A)ᶜ) +
          chargePrice G t r U (priceTarget .d3 b α) K z / 2 +
          priceSlack .d3 b α / 4 * (pairs G U t ψ + path G U b c t ψ) +
          x / 2 * volume .d3 U L

end FromZero.Patch
