-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneWeight
public import FromZero.PlaneSum
public import FromZero.PlaneConditions
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open FromZero FromZero.Labels FromZero.Leaf FromZero.Patch
open Join Restore Coherent Absorb CellSurface
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {ψ : Vec .d2 L} {P : Recorded .d2 L n} {f : Ensemble .d2 L}


open Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable [NeZero p] [NeZero p₁] {W : Window}

def changedWeight (R : ℝ) (S A : Region .d2 L) (v : CWave .d2 L) :=
  (occupation .d2 (S.biUnion (cube G.q)) v +
    occupation .d2 ((A.biUnion (neighborhood .d2 G.q 3)).biUnion (cube G.q)) v) /
    ((G.q:ℝ)/R)^2

lemma changed_bounds (hr : 0 < R) (S A : Region .d2 L) (v : CWave .d2 L) :
    0 ≤ G.changedWeight R S A v ∧
    occupation .d2 (S.biUnion (cube G.q)) v ≤ ((G.q:ℝ)/R)^2 * G.changedWeight R S A v ∧
    occupation .d2 ((A.biUnion (neighborhood .d2 G.q 3)).biUnion (cube G.q)) v ≤
      ((G.q:ℝ)/R)^2 * G.changedWeight R S A v := by
  have hn := Crude.occupation_nonneg .d2 (S.biUnion (cube G.q)) v
  have hn' := Crude.occupation_nonneg .d2 ((A.biUnion (neighborhood .d2 G.q 3)).biUnion (cube G.q)) v
  have hq := G.grid.positive
  unfold changedWeight
  rw [mul_div_cancel₀ _ (by positivity : ((G.q:ℝ)/R)^2 ≠ 0)]
  exact ⟨div_nonneg (add_nonneg hn hn') (sq_nonneg _),le_add_of_nonneg_right hn',le_add_of_nonneg_left hn⟩

set_option maxHeartbeats 2500000 in
theorem planar_record
    (hU : 0 < U) (he : R = polaronR .d2 U) (hw : 0 < w)
    (hc : LayerConditions L p p₁ l l₁ G.q W R w m μ δ τ) (hq : 2 ≤ G.q)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) (t : Draw .d2 G.q)
    (hP : (filled (voidSide G s t) f).RecordedBy P) (hg : IsLocalGauge (torusGraph 2 L) g) :
    let π := Exterior.law hq p l (inside G s r)
    let B := voidSide G s t
    let F := family P g
    let A := Heat.hotCore .d2 L G.q G.M R C₂ (FromZero.Leaf.phase G s) F r
    let ψt := psiTildeHot G.q A
    π.mean (layerPrice p p₁ l l₁ W G.q R μ δ τ Bᶜ A F) +
      weightedKinetic .d2 R ψt F - m * weightedOccupation ψt F +
      ((1/441:ℝ)/4) * ∑ Q ∈ G.earning s r R C₂ F, familyExcess p₁ l₁ G.q W R F Q ≤
    π.mean (fun I => projectedEnergy P U (exchangeDensity 2) m (I ∪ B)ᶜ +
      (boundary .d2 L (I ∪ B)).card / R^2) +
    planeBulk δ ((G.q:ℝ)/R) * (∑ i, G.layerWeight s U (coord F i)) +
    planeChange * (∑ i, G.changedWeight R (changesAt G s r U C₂ F)
      (G.earning s r R C₂ F) (coord F i)) + 8*(L:ℝ)/R^2 := by
  intro π B F A ψt
  have hR : 0 < R := he.symm ▸ HubbardSurface.polaronR_pos .d2 hU
  have hL := hc.even.1
  have hl := hc.geometry.fine_small
  have hl' := hc.geometry.fine_large
  have hls := hc.bigSmall
  have hlg := hc.bigLarge
  have hloc := fun I (hi : 0 < π.weight I) => snapped_near hc.small hl hi
  have hz (x) (hx : x ∈ B) : (filled B f).avg (emptyOp x) = 0 := filled_empty _ hx
  have hn : nsq F = 1 := register_unit P hg
  let E := G.earning s r R C₂ F
  let S := changesAt G s r U C₂ F
  let Y := nearCubes G s
  let u := FromZero.Leaf.phase G s
  have hshape : SurfaceLaw .d2 R w 10 G.q (inside G s r) π := by
    unfold π
    rw [inside_eq]
    exact Exterior.shape G.grid hc.small hl hc.geometry.surface u r
  have hsup := Heat.profile_hot (R := R) (M := G.M) (C₂ := C₂) (f := F) (r := r)
    (u := u) G.grid (by omega) (π := π) (fun I hi => by rw [← inside_eq]; exact (hloc I hi).1)
  have hsub : boundaryCubes G s r ∪ Heat.hotZone .d2 L G.q G.M R C₂ u F r ⊆ S := by
    unfold S changesAt
    rw [← he]
    exact Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)
  have hy : Y ⊆ corners .d2 L G.q := by rw [← base_corners]; exact Finset.filter_subset _ _
  have hprof := Heat.support_split G.grid (by omega) hw hR hshape hc.stop G.M r C₂ u F
  have hsupport : HeatSupport π W G.q A (S.biUnion (cube G.q)) :=
    fun x hx => hprof x (fun hh => hx (Finset.biUnion_subset_biUnion_of_subset_left (cube G.q) hsub hh))
  have hb : π.mean (fun I => ∑ i, Flex.activeExterior .d2 R m Iᶜ Bᶜ (coord F i)) ≤
      π.mean (fun I => projectedEnergy P U (exchangeDensity 2) m (I ∪ B)ᶜ +
        (boundary .d2 L (I ∪ B)).card / R^2) := by
    refine π.mean_le fun I hi => ?_
    rw [he]
    exact active_register hU hP hg (void_gap (hloc I hi) hr t) hz m
  refine le_trans (register_layer (p := p) (p₁ := p₁) (l := l) (l₁ := l₁)
    W G.q R m μ δ τ π A B E hn (fun i => G.layerWeight s U (coord F i))
    (fun i => G.changedWeight R S E (coord F i)) ?_)
    (add_le_add (add_le_add (add_le_add hb le_rfl) le_rfl) le_rfl)
  intro i
  have hn' := G.card_layerWeight hU s (coord F i)
  have hnone : occupation .d2 B (coord F i) = 0 :=
    (empty_internal (d := .d2) (B := B) (F := coord F i)
      (fun x hx => register_zero hP hg (hz x hx) i)).2
  have he₁ := averaged_exchange hR hc.even G.grid hc.small hc.large
    (by omega) (by omega) (by omega) (by omega) hc.threshold.le hc.tolerance.1.le
    hc.thin hc.thin' B Y π hy
    (fun I hi => G.dual_cover (hloc I hi) hr hM t)
    (fun I hi => ⟨fun x hx =>
      Finset.union_subset (boundary_near hr hM s) (surface_near (by omega) s)
        (two_rims t hw hR hshape hi x hx),
      fun z _ j => (two_planes t hshape hi z j).trans (by norm_num)⟩)
    (coord F i) hn'
  obtain ⟨hN₂,hS₂,hS₃⟩ := G.changed_bounds hR S E (coord F i)
  refine component_split (by omega) hq G.grid hc.small hc.large W hc.alpha.ge
    (by rw [hc.alpha]; norm_num [alphaMin2D]) hR hc.width hc.tolerance.1 hc.tolerance.2
    hc.threshold hl (by omega) hc.stop hc.big hls hlg hc.slope hc.chemical hc.stop_price
    hc.truncation hc.loss hc.test hc.test' (inside G s r) A B (S.biUnion (cube G.q)) E
    (coord F i) hnone ((mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)).trans hn') hN₂
    (Finset.filter_subset _ _) hsup hsupport (fun z hz x hx => G.earning_kept hr hloc F hz hx)
    hS₂
    (G.support_layerWeight hU he hc.width hr hM t hloc hP hg i ?_)
    hS₃ he₁
  intro x hx
  exact left_ne_zero_of_mul (Finset.mem_filter.mp hx).2

end ExactHubbard.Layout
