-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReferenceDraw
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open WeakExchange.Geometry Spin Coherent JointState GluePrice GlueAverage CellSurface FullCharge
variable {D₀ : Setup} {m p b η R w M δ W : ℝ} {q j l : ℕ}
    {I J S : Region d L}

def walls (d : Dim) (C W : ℝ) := (2 * wallRate d C + W) * bondCoeff d

lemma spatial_average (hq : 2 ≤ q) (hp : CellParams L j l) (hd : q ∣ L) (hL : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hS : S ⊆ corners d L q) (hc : 0 ≤ C) (hW : 0 ≤ W) (hM : 0 ≤ M) :
    let O := S.biUnion (cube q)
    let π := draws d L hq j l
    π.mean (fun a => spatialFee R C W M (left O a) (right (gap R w) O a)) ≤
      (walls d C W / R + M * shellCoeff d * w) * area q R O := by
  intro O π
  obtain ⟨h₁,h₂,h₃⟩ := mean_bounds hq hp hd hL hR hw hl hs hS
  have hc' := wall_nn d hc
  unfold spatialFee
  rw [Law.mean_add,Law.mean_add,Law.mean_scale,Law.mean_scale,Law.mean_scale]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ hc')
    (mul_le_mul_of_nonneg_left h₃ (add_nonneg hc' hW)))
    (mul_le_mul_of_nonneg_left h₁ hM)).trans_eq ?_
  unfold O walls
  ring

theorem surface_average (h : TrialData D₀ Z U m p)
    (hr : R = polaronR d U) (hq : 2 ≤ q) (hp : CellParams L j l) (hd : q ∣ L) (h2 : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hsmall : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hS : S ⊆ corners d L q) (hδ : 0 ≤ δ) (hf : ReferenceBound Z U m p δ W g)
    (E : GlueAverage.Draw d L q j l → V d L → ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hcap : seaBulkDefect d L R (adjusted d D₀ U m) + 2*(D₀.C/U) + p ≤ M) :
    let O := S.biUnion (cube q)
    let π := draws d L hq j l
    let ρ := Exterior.law hq j l O
    (∀ a, 0 < π.weight a → ∀ t,
      let I := left O a
      let B := right (gap R w) O a
      trialMargin D₀ U p I B ≤
        box Z U m f I + chargeEdge U f I +
        (box Z U m (moved g t) B + chargeEdge U (moved g t) B) +
        (E a t + bulkError R (adjusted d D₀ U m) I B + bondFee d R I B)) →
    -p * ρ.mean (vol d R) - δ * volume d U L ≤
      ρ.mean (denseSide Z U m f) +
        π.mean (fun a => periodicMean d (E a)) +
        (walls d D₀.C₀ W / R + M * shellCoeff d * w) * area q R O := by
  intro O π ρ he
  have hgap := (gap_bounds hR hw hsmall hs).1
  have hh := spatial_average hq hp hd h2 hR hw hsmall hs hS D₀.hc.le hW hM
  have each (a) (ha : 0 < π.weight a) :=
    reference_draw h hr (GlueAverage.disjoint hp (Nat.le_succ_of_le hgap) O a)
      hδ hf (E a) hcap (he a ha)
  have ht := π.mean_le each
  rw [Law.mean_add,Law.mean_scale,Law.mean_const,Law.mean_add,Law.mean_add] at ht
  unfold π at ht
  rw [mean_left hq j l O (vol d R),mean_left hq j l O (denseSide Z U m f)] at ht
  rw [sub_eq_add_neg]
  exact ht.trans (add_le_add le_rfl hh)

end FromZero.Patch
