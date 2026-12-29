-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.JoiningFloor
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

open Leaf Coherent Restore
variable {D₀ : Setup} {b m p η : ℝ} {I J : SetOfSites d L} {Ξ : Ensemble d L}

open MeasureTheory

lemma point_trial (h : TrialData D₀ Z U m p) (hg : Gap (d := d) I J)
    (ψ : Vec d L) (hd : ∀ x ∉ I ∪ J, doubleOp x ψ = 0) :
    trialMargin D₀ U p I J * ‖ψ‖^2 ≤
      expect (boxTest Z U m I) ψ + expect (boxTest Z U m J) ψ +
      expect (layerTest (d := d) U (exchangeDensity d.toNat)
        (adjusted d D₀ U m) (I ∪ J)ᶜ) ψ := by
  by_cases hz : ψ = 0
  · simp [hz,expect]
  have hψ := norm_pos_iff.mpr hz
  let t := ‖ψ‖⁻¹
  let φ := (t:ℂ) • ψ
  have hn : ‖φ‖ = 1 := by simp [φ,t,norm_smul,hψ.ne']
  let F := pureState (d := d) φ hn
  have hc (x) (hx : x ∉ I ∪ J) : F.avg (doubleOp x) = 0 := by
    rw [pure_avg hn,expect]
    simp [φ,hd x hx]
  have he := trial_lower h hg hc
  rw [← box_avg,← box_avg,← layer_avg] at he
  simp only [F,pure_avg,φ,scale_expect,t,inv_pow] at he
  field_simp at he
  exact he

theorem grouped_trial {ι : Type} [Fintype ι]
    (h : TrialData D₀ Z U m p) (hg : Gap (d := d) I J)
    (F : ι → Vec d L) (hd : ∀ i, ∀ x ∉ I ∪ J, doubleOp x (F i) = 0) :
    trialMargin D₀ U p I J * tested (d := d) 1 F ≤
      tested (d := d) (boxTest Z U m I) F + tested (d := d) (boxTest Z U m J) F +
      tested (d := d) (layerTest (d := d) U (exchangeDensity d.toNat)
        (adjusted d D₀ U m) (I ∪ J)ᶜ) F := by
  simp only [tested,expect_one (d := d),Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => point_trial h hg (F i) (hd i)

/-- Only the upper estimate of the layer energy needs to be
integrable. The spin assignments can be chosen separately for
each measured outcome of the exterior. -/
theorem measured_trial {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω}
    (h : TrialData D₀ Z U m p) (hg : Gap (d := d) I J)
    {F : Ω → ι → Vec d L} (h₁ : Observes ν I f F) (h₂ : Observes ν J g F)
    (hd : ∀ z i, ∀ x ∉ I ∪ J, doubleOp x (F z i) = 0)
    {b : Ω → ℝ} (hb : Integrable b ν)
    (hcap : ∀ᵐ z ∂ν, tested (d := d) (layerTest (d := d) U (exchangeDensity d.toNat)
      (adjusted d D₀ U m) (I ∪ J)ᶜ) (F z) ≤ b z) :
    trialMargin D₀ U p I J ≤ box Z U m f I + box Z U m g J + ∫ z, b z ∂ν := by
  let C := trialMargin D₀ U p I J
  obtain ⟨hi,he⟩ := h₁ 1 .one
  obtain ⟨hi₁,he₁⟩ := h₁ _ (box_local h.applies.2.2.1 m I)
  obtain ⟨hi₂,he₂⟩ := h₂ _ (box_local h.applies.2.2.1 m J)
  have hh := integral_mono_ae (hi.const_mul C) ((hi₁.add hi₂).add hb)
    (hcap.mono fun z hz => (grouped_trial h hg (F z) (hd z)).trans
      (add_le_add_right hz _))
  simp only [Pi.add_apply] at hh
  have hi₃ : Integrable (fun z =>
      tested (d := d) (boxTest Z U m I) (F z) +
      tested (d := d) (boxTest Z U m J) (F z)) ν := hi₁.add hi₂
  rw [integral_const_mul,he,avg_identity,mul_one,integral_add hi₃ hb,
    integral_add hi₁ hi₂,he₁,he₂,box_avg,box_avg] at hh
  exact hh

end FromZero.Patch
