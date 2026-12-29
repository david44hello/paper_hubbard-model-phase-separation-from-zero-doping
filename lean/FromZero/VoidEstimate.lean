-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.VoidAbsorb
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

open Labels Leaf
variable {G : Layout d L} {t : G.Record} {D₀ : Setup} {b c δ S η : ℝ} {M h : ℕ}

/-- The shift can be chosen before selecting a radius, a dense surface,
or any spin measurement. The lower bound holds on the actual
transformed electron state. -/
def VoidEstimate (G : Layout d L) (Z : Potential d L) (U b c δ η : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1,
    ∃ u : Draw d G.q, -(η * volume d U L) ≤
      energy Z U (mZero d U) (pureState (d := d) ψ hn) (Low.translated (voidCore G t) u) +
      δ * (area G U t ψ + pairs G U t ψ + path G U b c t ψ)

lemma void_estimate (hz : Applies D₀ U Z) (hu : 0 < U)
    (hs : 1 ≤ G.scale U 0) (hm : 20 ≤ G.M) (hη : 0 < η) (hδ : 0 < δ)
    (hq : Cheap G D₀ U δ) (hf : HasReference D₀ Z U (η/2)) (hfloor : Floor Z U (η/2))
    (b c : ℝ) :
    VoidEstimate G Z U b c δ η := by
  intro h hh t _ ψ hψ hsup hn
  have h4 : 4 ≤ G.q := (Nat.succ_le_succ D₀.hs).trans hq.1
  obtain ⟨s,he⟩ := one_shift hz (half_pos hη) hf hfloor (voidCore G t)
    (pureState (d := d) ψ hn)
  obtain ⟨u,hu'⟩ := offset_fits h4 s
  dsimp only at he
  rw [← hu'] at he
  have h₁ := surface_absorb hu hs hm hq hδ hn t
  have h₂ := defects_absorb hu hm hq u hh hψ hn hsup
  refine ⟨u,?_⟩
  unfold Low.translated at h₂ ⊢
  linarith only [he,h₁,h₂]

theorem void_law (d : Dim) (D₀ : Setup) (M : ℕ) (hM : 20 ≤ M) (hS : 1 ≤ S) (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D₀ U Z →
        ∀ G : Layout d L, rangeOf G M G.k U S → ∀ b c : ℝ, VoidEstimate G Z U b c δ η := by
  filter_upwards [inexpensive d D₀ M hS hδ,total_floor d,eventually_gt_atTop (0:ℝ)]
    with U hq hf hu
  intro η hη
  filter_upwards [hf (η/2) (half_pos hη),reference_limit d D₀ hu (half_pos hη)]
    with L hf href
  intro inst Z hz G hg b c
  exact void_estimate hz hu hg.1.2.2.2.1 (hg.2.1.symm ▸ hM) hη hδ (hq L G hg)
    (href Z hz) (hf D₀ Z hz) b c

end FromZero.Patch
