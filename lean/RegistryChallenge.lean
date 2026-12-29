-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MainClaims
public import FromZero.Price
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Lemma 2.1. Exact conjugation and the charge estimate with period four. -/
def lemma_2_1 : Prop := ∀ d : Dim, CircuitLaw d

/-- Lemma 3.1. Both kinds of local change and the conditional matching law. -/
def lemma_3_1 : Prop := ∀ d : Dim, Match.LocalLaw d

/-- Lemma 3.2. The finite-time and discounted bounds along each possible trajectory. -/
def lemma_3_2 : Prop := ∀ d : Dim, ∀ L : ℕ, ∀ [NeZero L], Match.HolesBound (V d L)

/-- Lemma 3.3. The affinity losses for both changes at the start and in a step. -/
def lemma_3_3 : Prop := ∀ d : Dim, Match.StepLaw d

/-- Lemma 3.4. The two insertion estimates summed over admissible additions. -/
def lemma_3_4 : Prop := ∀ d : Dim, Match.InsertLaw d

/-- Proposition 4.1. Cleaning on every nonnegative charge sector. -/
def proposition_4_1 : Prop := ∀ d : Dim, CleaningLaw d

/-- Corollary 4.2. Open paths, the stopping gain and split marks. -/
def corollary_4_2 : Prop := ∀ d : Dim, Match.GainLaw d

/-- Lemma 4.3. Variation of a smooth count under a move or addition. -/
def lemma_4_3 : Prop := ∀ d : Dim, Match.CountLaw d

/-- Lemma 5.1. Contour, child, neighborhood and decay estimates. -/
def lemma_5_1 : Prop := ∀ d : Dim, Labels.ContourLaw d

/-- Lemma 5.2. Price at one node, including the zero case. -/
def lemma_5_2 : Prop := ∀ d : Dim, FromZero.PriceLaw d

/-- Proposition 5.3. Localization and seed price with a common rapidly decreasing error. -/
def proposition_5_3 : Prop := ∀ d : Dim, FromZero.ChainLaw d

/-- Proposition 6.1. The leaf estimate with the same rate as Proposition 5.3. -/
def proposition_6_1 : Prop := ∀ d : Dim, FromZero.LeafLaw d

def leafMean (G : Layout d L) (U b c₅ : ℝ) (ψ : Vec d L) :=
  ∑ s ∈ leaves G, avg (d := d) (branch G U b c₅ s ψ)
    (fun X => P G U s X + Jcost G U b c₅ s X)

def noContour (G : Layout d L) (U b c₅ : ℝ) :=
  ∀ s ∈ leaves G, ∀ X, Match.allowed (defects (d := d) X) → amp G U b c₅ s X ≠ 0 →
    ∀ z ∈ G.centers G.k, nonfull G s G.k z → pay G U s X (G.triple G.k z) = 0 →
      G.baseSet G.k z ⊆ voids G s

/-- Both bounds apply at the same scales. For each fixed depth the tolerance
on the energy per volume is chosen after the desired error per volume. -/
def SmallCost (d : Dim) (D : Setup) (a : Rate) (b c₅ S U C : ℝ) (M : ℕ) :=
  ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
    ∀ G : Layout d L, rangeOf G M k U S → noContour G U b c₅ ∧
      ∀ h ≤ torusSites d L, (h:ℝ) ≤ upper d b * volume d U L →
      ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 → |grandCost Z U h ψ| ≤ δ * volume d U L →
        leafMean G U b c₅ ψ ≤ C * errorAt a G U b c₅ * h + η * volume d U L

def SmallLaw (d : Dim) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∀ D : Setup, ∃ a limit, Chain d D a limit ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c₅ ∈ Set.Ioc (0:ℝ) (limit c₄),
    ∀ᶠ S : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ U : ℝ in atTop, SmallCost d D a b c₅ S U C M

/-- Corollary 7.2. Near-minimal grand energy controls the two costs, and an
unpaid nonfull top block consists of void cubes. -/
def corollary_7_2 : Prop := ∀ d : Dim, SmallLaw d

end FromZero
