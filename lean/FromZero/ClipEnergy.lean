-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ClipTotal
public import FromZero.ClipSites
public import FromZero.ClipTerms
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {n n' : ℕ} {r : Recorded d L n} {r' : Recorded d L n'}
    {g : TJConf (V d L) → ℝ} {A S : Region d L} {U R μ p : ℝ} {D₀ : FromZero.Setup}
    {Z : FromZero.Potential d L} {f : Ensemble d L} {κ : Type} [Fintype κ]
    {F : TJConf (V d L) → EuclideanSpace ℂ κ}

def clipCost (d : Dim) (C₀ ε : ℝ) := clipRate d C₀ + 2 * (FromZero.Patch.localRate d C₀ + ε)

lemma clipCost_nn (d : Dim) {C₀ ε : ℝ} (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    0 ≤ clipCost d C₀ ε := by
  unfold clipCost clipRate FromZero.Patch.localRate
  positivity

set_option maxHeartbeats 1400000 in
theorem clip_energy (h : FromZero.Patch.TrialData D₀ Z U μ p)
    (hR : 1 ≤ polaronR d U) (hm : 0 ≤ μ)
    (hU : 300000 ≤ U) (hL : 4 ≤ L)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (hb : Bipartite (torusGraph d.toNat L))
    (hf : Records g f F) (S A : Region d L) :
    let R := polaronR d U
    let m := FromZero.Patch.adjusted d D₀ U μ
    let Q := removeHolesEuclidean (stdSign _) 0 (thetaS d R S A) F
    FromZero.Patch.box Z U μ (clip R S A f) A - surfaceEnergy d R m A Q ≤
      FromZero.Patch.box Z U μ f A - surfaceEnergy d R m A F +
        clipCost d D₀.C₀ (D₀.C/U) * regionVol (d := d) U (lostSites d R S A) := by
  intro R m Q
  let Y := clip R S A f
  obtain ⟨j,v,hv⟩ := Leaf.recorded_exists f
  obtain ⟨j',v',hv'⟩ := Leaf.recorded_exists Y
  have hQ : Records g Y Q := records_removed (by omega) hg hb hf (thetaS d R S A)
    (lostSites d R S A) (fun _ hx => thetaS_eq_zero_of_notMem_lostSites d R S A hx)
  have hu : 0 < U := by linarith only [hU]
  have h₁ := clip_links (by linarith only [hU] : 4 ≤ U) hR (by omega) A S hv hv'
  have h₂ := clip_sites (D₀ := D₀) hU hm (FromZero.Patch.background d U) A S f 0
    (fun _ => by simp; positivity)
  have h₃ := FromZero.Patch.change_terms h.applies.2.2.1 hu D₀.hc (thetaS d R S A) A (lostSites d R S A) f
  unfold R
  rw [records_surface hg hL hu hQ hv',records_surface hg hL hu hf hv,FromZero.Patch.box,FromZero.Patch.box]
  dsimp only [clipCost,Y,clip,m,R,add_mul] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end ExactHubbard.Coherent
