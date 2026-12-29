-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SelectSurface
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface FixedU.Marginal

set_option maxHeartbeats 2400000 in
theorem cubic_projected :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧
    ∀ {L j : ℕ} [NeZero L] (G : Layout .d3 L) {D₀ : Setup}
      {C C₂ b w ς ζ τ η U m x c μ ε α K γ : ℝ} {Z : Potential .d3 L} {W : Window},
    TrialData D₀ Z U m (pressure .d3 U b m + x/2) → 0 < x → 0 < α →
    ∀ (hq : 2 ≤ G.q) (hτ : 0 < τ),
    PhysicalComparison D₀ Z U m b C C₂ w ς ζ η (x/2) hτ hq →
    standard G U → affordable G D₀ U (priceSlack .d3 b α / 4) →
    ∀ (hp : CellParams L j (Exterior.side (polaronR .d3 U))),
    8*Exterior.side (polaronR .d3 U) ≤ G.q →
    ∀ D : Cells .d3 L (polaronR .d3 U) w, D.k ∣ G.q → D.offset = 0 →
    b ∈ Set.Ioo (0:ℝ) (1/8) → 1 ≤ w → w ≤ 3*G.scale U 0 → 0 < η → 2*η ≤ b →
    joinArea C D₀.C₀ C₂ ς B * (1/w+b) ≤ priceTarget .d3 b α / 2 →
    joinPrice D₀.C₀ C₂ w ς ζ η H ≤ K / 2 →
    CollarGain G U b c α K γ x C₂ τ μ ε η W hq hp hτ D →
    projectedGain G Z U b c m α x K γ := by
  obtain ⟨B,H,hB,hH,hjoined⟩ := cubic_joined
  refine ⟨B,H,hB,hH,?_⟩
  intro L j inst G D₀ C C₂ b w ς ζ τ η U m x c μ ε α K γ Z W hf hx hα hq hτ hc
    hstd ha hp hlq D hd hoff hb hw hw3 hη hηb hwall hside hgain
  have hu : 0 < U := by linarith only [D₀.hu,hf.applies.1]
  have hR := HubbardSurface.polaronR_pos .d3 hu
  have heven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hstd.1)
  obtain ⟨g,hg⟩ := exists_localGauge (torusGraph 3 L) (torus_bipartite 3 L heven)
  intro h hh t ht ψ hψ hs hn u A f n P₀ hP
  let F := family P₀ g
  obtain ⟨T,hT⟩ := spin_realization G hp hτ hR Aᶜ F (register_unit P₀ hg) D W μ ε η
  let hv := validCellParams_iff_cellParams.mpr hp
  let β := recordBeta hv hτ G.q D η F
  let z := G.profile D W η C₂ F β T Aᶜ
  have hz (a) : z a ∈ Set.Icc (0:ℝ) (2 * G.scale U 0 ^ Dim.d3.toNat) := by
    rw [show G.scale U 0 = (G.q:ℝ) / polaronR .d3 U by
      simp [Layout.scale,Layout.sideAt,G.base]]
    exact G.profile_bounds hR (recordBeta_nonneg hv hτ G.q D η F) a
  refine ⟨z,fun a => (hz a).1,fun a _ => (hz a).2,?_⟩
  intro r hr hm
  have hsl := slack_pos .d3 hb.1 hα
  have he := hjoined G hf (half_pos hx).le (by positivity : 0 ≤ priceSlack .d3 b α / 4)
    hq hτ hc hh hψ hn hstd ha hr hm hg u hp hlq D hd hoff hP hT hb ht hs hw hw3 hη hηb
    hwall hside
  let π := Exterior.law hq j (Exterior.side (polaronR .d3 U)) (inside G t r)
  exact surface_select G hu hb.1 hα f A z π (fun _ hI => snapped_near hp hlq hI)
    he (hgain h hh t ht ψ hψ hs hn u n P₀ hP g hg T hT r hr hm)

end FromZero.Patch
