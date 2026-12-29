-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.JointRegular
public import FromZero.FirstBound
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

open ChainRate

def FirstLaw (d : Dim) (D : Setup) (R H : ℝ) :=
  ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M →
    ∀ δ : ℝ, 0 < δ → H * δ ≤ 1/20 → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ η : ℝ, 0 < η →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
    ∀ G : Layout d L, rangeOf G M G.k U S → Prescribed G →
      firstBound G Z U b c δ (levelLoss R G U b c G.k) η H

lemma seeds_good {r : ℕ} {S : ℝ} (hu : 0 < U) (hr : 1 ≤ polaronR d U)
    (hC : 2 ≤ C) (hr' : (2:ℝ)^(2*d.toNat+2) * r ≤ C)
    (hs : 4 ≤ S) (hs' : C ≤ S)
    (hhigh : (20*(S+1)*overlapFactor d)^2 ≤ U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hG : G.scale U 0 ∈ Set.Icc S (S+1)) (t : G.Record) :
    (joint G U b c t).good d.toNat r (distance (d := d)) C (C/G.q) :=
  joint_good _ hC (singles_regular G hu b c t r (by linarith only [hC]) hr'
    (q_large hu hr (hs'.trans hG.1)) (small_seeds hu hb hc hs hG hhigh t))

/-- The first lower bound in Section 6. Pair costs are kept as
selection probabilities, so the positive coefficient is uniform
in the base width. -/
theorem first_law (d : Dim) (D : Setup) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ R : ℝ in atTop, FirstLaw d D R H := by
  let C := max (2:ℝ) (max (kappaConst d+1) (2^(2*d.toNat+2)*(D.s₀:ℝ)))
  have hC : 2 ≤ C := le_max_left _ _
  have hC' : 0 < C := by linarith
  have hr' : (2:ℝ)^(2*d.toNat+2) * D.s₀ ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hm' : kappaConst d+1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hD : 0 < D.C := by linarith only [D.hu]
  obtain ⟨K,hK,hcl⟩ := cleaning_law d D.s₀ D.hs D.C₀ C D.hc hC'
  obtain ⟨B,hB,hdiag⟩ := surface_seed_sum d
  refine ⟨K*C^2 + 1,by positivity,?_⟩
  have hseed : ∀ᶠ R : ℝ in atTop, Record.seedInput d D R := seed_goal d D
  filter_upwards [hseed,eventually_ge_atTop (0:ℝ)] with R hR hR'
  intro b hb M hm δ hd hδ c hc
  filter_upwards [hR b hb M hm δ hd c hc,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop C] with S hpr hs hs'
  filter_upwards [hpr,hcl,initial_bounds d,uniform_floor d,diagonal_eventual d M
    (S := S) hK.le hD hB.le hd,eventually_ge_atTop D.C,radius_large d,
    eventually_ge_atTop ((20*(S+1)*overlapFactor d)^2)] with U hpr hcl hμ hf hdg hu hr hhigh
  have hμ' : mZero d U ∈ Set.Icc (0:ℝ) C := ⟨hμ.1.1,hμ.1.2.trans hm'⟩
  have hu' := hD.trans_le hu
  have he : D.C/U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hD.le hu'.le,(div_le_one hu').mpr hu⟩
  intro η hη
  filter_upwards [hf η hη] with L hf
  intro inst Z hz G hG hp
  have hg := seeds_good hu' hr hC hr' hs hs' hhigh hb hc hG.2.2.2
  refine first_bound hu' he.1 hK.le (by linarith only [hC] : 1 ≤ C)
    hdiag hB.le hd.le (Record.levelLoss_nn hu' hR' G b c G.k) hδ
    (hpr L G hG hp) hz hf hG.1.2.2.2.1 (hdg L G hG) (fun t => (hg t).1) ?_
  exact fun h hh t ψ hψ => hcl L hz.2.1 _ he Z hz.2.2.1 _ hμ' _ _ (hg t) h hh ψ hψ

end FromZero.Leaf
