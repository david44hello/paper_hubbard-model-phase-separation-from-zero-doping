-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ClipEnergy
public import WeakExchange.JointHotCutBridge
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

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Region d L}
    {τ R w ς : ℝ} {kc : ℕ} {P P' : Finset (Region d L)}
    {ι ι' κ κ' K H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] [Fintype H]
    {s : Side A τ P ι κ} {r : Side B τ P' ι' κ'} (G : Gluing R w ς kc s r K H)
    {U μ p : ℝ} {Z : FromZero.Potential d L} {D₀ : FromZero.Setup} {f f' : Ensemble d L}
    {col : V d L → Bool}
    {g : TJConf (V d L) → ℝ}
open JointHotCut HotCubes

set_option maxHeartbeats 1600000 in
/-- Exchange a bound for the modified projected wave for a bound on the
unmodified physical inputs, with a fee for the affected region only. -/
theorem clip_compare (h : FromZero.Patch.TrialData D₀ Z U μ p)
    (hu : 300000 ≤ U) (hL : 4 ≤ L) (hpol : 1 ≤ R) (hm : 0 ≤ μ)
    (hbip : Bipartite (torusGraph d.toNat L))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hf : Records g f s.wave) (hf' : Records g f' r.wave)
    (hR : R = polaronR d U) (hτ : 0 < τ)
    (i₀ : H) (S : Region d L) (Ξ : Output d L)
    (hr : Resolves (Gluing.productMeasure A B τ P P' ι ι') (JointHotCut.trial G S 0) Ξ)
    (hi : SameReducedState A Ξ (removed s R S 0).wave)
    (hj : SameReducedState B Ξ r.wave)
    (E : ℝ) :
    let m := FromZero.Patch.adjusted d D₀ U μ
    surfaceEnergy d R m Finset.univ Ξ ≤ surfaceEnergy d R m A s.wave +
      surfaceEnergy d R m B r.wave + E →
    FromZero.Patch.trialMargin D₀ U p A B ≤
      FromZero.Patch.box Z U μ f A + chargeEdge U f A +
      (FromZero.Patch.box Z U μ f' B + chargeEdge U f' B) +
        (E + clipCost d D₀.C₀ (D₀.C/U) * regionVol (d := d) U (lostSites d R S A)) := by
  intro m he
  have h₁ := clip_energy h (by rwa [← hR]) hm hu hL hg hbip hf S A
  have h₂ := clip_edge R S A f U
  have h₃ := clip_records (s := s) R S (by omega) hg hbip hf
  obtain ⟨col,hc⟩ := hbip
  have h₄ := clipped_trial G S h hc hL i₀
    (realized hc (one_mul 1) (by omega) hg hτ h₃)
    (realized hc (prefix_sq A) (by omega) hg hτ hf') hr
  rw [increment,← hR,hi.surfaceEnergy_eq _ _ (Finset.Subset.refl A),
    hj.surfaceEnergy_eq _ _ (Finset.Subset.refl B)] at h₄
  dsimp only at h₁
  rw [← hR] at h₁
  change _ - surfaceEnergy d R m A (removed s R S 0).wave ≤ _ at h₁
  unfold m at *
  linarith only [h₁,h₂,h₄,he]

end ExactHubbard.Coherent
