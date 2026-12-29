-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ActiveMass
public import FromZero.HotSupport
public import FromZero.FineRecord
public import WeakExchange.ExteriorRadius
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
open Labels Leaf Coherent Absorb CellSurface Restore
open HubbardCoexistence.Phys.Plaquette
open Exterior (smallCosts smallKinetic)
open WeakExchange.Outside (extProfile nonVoidZone extNonVoidCubes cubeWeight
  weightedKinetic weightedOccupation unifSiteLaw siteCorner)
variable {L : ℕ} [NeZero L] (G : Layout .d3 L)

def regionCost (s : G.Record) (U : ℝ) (ψ : Vec .d3 L) (_hn : ‖ψ‖ = 1) (f : Ensemble .d3 L) :=
  Contours.thickFactor .d3 * ((G.M:ℝ)+2)^Dim.d3.toNat * G.scale U 0 ^ Dim.d3.toNat *
    avg (d := .d3) ψ (P G U s) + f.avg (localVacancies (collar G s)) /
      (rhoStarConst .d3 * G.scale U 0 ^ Dim.d3.toNat)

def layerBill [Flex.Mesh] {ι : Type} [Fintype ι] (W : Window) (l : ℕ) (R μ δ τ : ℝ)
    (B : Region .d3 L) (F : Heat.Family ι .d3 L) (A : Region .d3 L)
    (I : Region .d3 L) :=
  mixedMean l τ (unifSiteLaw .d3 L) Bᶜ (coord F) (fun v z ω =>
    reducedPrice W R μ δ Iᶜ (psiHot G.q A) (psiHot_mem_Icc G.q A)
      (mixedPairObs l τ Bᶜ (coord F) v z ω))

set_option maxHeartbeats 2600000 in
theorem cubic_layer :
    ∃ C : ℝ, 0 < C ∧ ∀ {q l N : ℕ} [NeZero N] (W : Window)
      {U b R m μ δ δ' τ CII ξ : ℝ},
      1/2 ≤ W.α → 2 ≤ N → 1 ≤ l → 8*l ≤ q →
      (loopLen 3 (2*l) : ℝ) ≤ q → W.stop ≤ q →
      0 < U → 0 < b → R = polaronR .d3 U → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ →
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 → 0 < ξ →
      0 ≤ CII → |m - R^2*μ| ≤ δ' →
      smallKinetic C CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Flex.Mesh] (G : Layout .d3 L),
        G.q = q → Flex.SpinLabelOneBodyFixedShift L l W R δ' CII (loopLen 3 (2*l) : ℝ) ((1800+4)/(q:ℝ)) →
        ∀ {p n r : ℕ} {w C₂ : ℝ} {s : G.Record} {ψ : Vec .d3 L}
          {P : Recorded .d3 L n} {g : TJConf (V .d3 L) → ℝ},
        CellParams L p l → 0 < w → 10*w*R + 6*(l:ℝ) ≤ G.q → 0 < C₂ →
        ∀ (hq : 2 ≤ G.q), 10 ≤ r → r+10 ≤ G.M → standard G U → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d3 G.q,
        (filled (voidSide G s t) (pureState (d := .d3) ψ hn)).RecordedBy P →
        IsLocalGauge (torusGraph 3 L) g →
        let π := Exterior.law hq p l (inside G s r)
        let B := voidSide G s t
        let f := filled B (pureState (d := .d3) ψ hn)
        let F := family P g
        let A := Heat.hotCore .d3 L G.q G.M R C₂ (phase G s) F r
        let ψt := psiTildeHot G.q A
        π.mean (layerBill G W l R μ δ τ B F A) +
          weightedKinetic .d3 R ψt F - m * weightedOccupation ψt F ≤
        π.mean (fun I => projectedEnergy P U (exchangeDensity 3) m (I ∪ B)ᶜ +
          (boundary .d3 L (I ∪ B)).card / R^3) +
        (C * (1+|R^2*μ|)*δ*((G.q:ℝ)/R)^3 + C * 12 * ((l:ℝ)/R) * ((G.q:ℝ)/R)^2) *
          regionCost G s U ψ hn f +
        C * (1+1800+1800^2+4^2) * ((G.q:ℝ)/R) *
          (f.avg (localVacancies ((changesAt G s r U C₂ F).biUnion (cube G.q))) /
            (8*rhoStarConst .d3*((G.q:ℝ)/R)^3)) + ξ * volume .d3 U L := by
  obtain ⟨C,hC,hred⟩ := fine_record
  refine ⟨C,hC,?_⟩
  intro q l N _ W U b R m μ δ δ' τ CII ξ hα hN hl hlq hloop hst hU hb hRJ hsR hδ hδ1
    hd hd1 ht hbond hξ hII hsl hkin hcost
  have hR : 0 < R := hRJ.symm ▸ polaronR_pos .d3 hU
  have he : R = polaronR .d3 (4/exchangeJ U) := by rw [hRJ,exchangeJ,div_div_eq_mul_div]; congr 1; ring
  have ha := hred q l N W (b := b) (A := 12) (C_φ := 1800) (C_ψ := 4)
    hα hN hl (by omega) hloop (by unfold exchangeJ; positivity) he hsR hδ hδ1 hd hd1 ht hbond hξ
    (by norm_num) hII (by norm_num) (by norm_num) hsl hkin hcost
  filter_upwards [ha,eventually_ge_atTop 4] with L hL h4
  intro inst mesh G hq' hfix p n r w C₂ s ψ P g hp hw hcoll h₂ hq hr hrM hstandard hn t
    hP hg π B f F A ψt
  subst q
  let O := inside G s r
  let v := phase G s
  let T := changesAt G s r U C₂ F
  have hshape : SurfaceLaw .d3 R w 10 G.q O π := by
    unfold π O
    rw [inside_eq]
    exact Exterior.shape G.grid hp hlq hcoll v r
  have hloc := fun I (hi : 0 < π.weight I) => snapped_near hp hlq hi
  have hsup := Heat.profile_hot (R := R) (M := G.M) (C₂ := C₂) (f := F) (r := r)
    (u := v) G.grid (by omega) (π := π) (fun I hi => by
      rw [← inside_eq]; exact (hloc I hi).1)
  have hsub : T ⊆ nearCubes G s := changes_near hU h₂ hP hg hr hrM
  have hc : T ⊆ corners .d3 L G.q := by
    rw [← base_corners]; exact hsub.trans (Finset.filter_subset _ _)
  have hzone : collarBoundary .d3 G.q O ∪ Heat.hotZone .d3 L G.q G.M R C₂ v F r ⊆ T := by
    unfold T changesAt
    rw [← hRJ]
    exact Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
  obtain ⟨_,hlip,haxis,hlap⟩ := Quartic.section8_profile (by omega : 3 ≤ L) hq p l O
  have hprofile := Heat.support_split G.grid (by omega) hw hR hshape hst G.M r C₂ v F
  have hz (x) (hx : x ∈ B) : f.avg (emptyOp x) = 0 := filled_empty _ hx
  have hx := hL G.grid (u := activeKind G B) B (active_cover G B) hfix π
    (psiHot G.q A) ψt (psiHot_mem_Icc G.q A) (psiHot_sq_add_psiTildeHot_sq G.q A) hsup
    T hc (fun I hi => ⟨fun x hx => Finset.mem_union_left _ (two_rims t hw hR hshape hi x hx),
      fun z _ j => (two_planes t hshape hi z j).trans (by norm_num)⟩)
    (fun x hx => hprofile x (fun hh => hx (Finset.biUnion_subset_biUnion_of_subset_left (cube G.q) hzone hh)))
    (fun x _ y h => (hlip x y h).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun x _ => (hlap x).trans (div_le_div_of_nonneg_right (by norm_num [Dim.toNat]) (by positivity)))
    (fun z a => (haxis z a).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun _ _ _ h => psiHot_lipschitz G.grid.positive A h.symm)
    h4 hU hRJ hP hg (fun I hi => void_gap (hloc I hi) hr t) hz (active_fits G hP hg hb)
  have hcost' {S : SetOfSites .d3 L} (hS : S ⊆ nearCubes G s) :
      Outside.cubeWeight G.grid (exchangeJ U) (normShadow F) S ≤ regionCost G s U ψ hn f :=
    (active_mass hU hS hP hg).trans (add_le_add (near_count hU hstandard hn hS) le_rfl)
  have h₁ := mul_le_mul_of_nonneg_left (hcost' (active_near hr hrM hloc t))
    (by positivity : 0 ≤ C * (1+|R^2*μ|)*δ*((G.q:ℝ)/R)^3)
  have h₂' := mul_le_mul_of_nonneg_left (hcost' hsub)
    (by positivity : 0 ≤ C * 12 * ((l:ℝ)/R) * ((G.q:ℝ)/R)^2)
  have hv : vol .d3 R (Finset.univ : Region .d3 L) = volume .d3 U L := by
    rw [hRJ,vol,sites_card]; rfl
  rw [hv] at hx
  dsimp only [f,F,T,B] at h₁ h₂' hx ⊢
  unfold layerBill
  linarith only [hx,h₁,h₂']

end FromZero.Patch
