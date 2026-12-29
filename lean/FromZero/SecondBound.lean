-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstLaw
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

/-- The second estimate of Section 6. The mean selected-pair cost
pays for long pairs. The path cost controls real holes in void cubes.
Both errors use less than the coefficient supplied by the first bound. -/
def secondBound (G : Layout d L) (Z : Potential d L) (U b c m α η : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ‖ψ‖ = 1 →
    3 * unitPrice d b α * area G U t ψ + gapCost d U b m * interiorVolume G U t ≤
      grandCost Z U h ψ + 1/40*(pairs G U t ψ + path G U b c t ψ) + η*volume d U L

def SecondLaw (d : Dim) (D : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ α : ℝ, 0 < α ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
      ∀ m : ℝ, supportAt d U b m → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
        ∀ G : Layout d L, rangeOf G M k U S → Prescribed G →
          secondBound G Z U b c m α η

theorem mean_bound {m α η δ a H : ℝ} (hu : 0 < U)
    (hsmall : H*δ ≤ unitPrice d b α)
    (h₁ : firstBound G Z U b c δ a η H)
    (h₂ : secondBound G Z U b c m α η) :
    LeafBound G Z U b c m α (1/80) (H/2) a η := by
  intro h hh t ht ψ hψ hsup hn
  have hA := h₁ h hh t ht ψ hψ hsup hn
  have hB := h₂ h hh t ht ψ hψ hsup hn
  obtain ⟨hp,_,hl⟩ := costs_nonneg G hu b c t ψ
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hp
  unfold interface
  unfold path area at hA hB
  unfold area at hsmall'
  unfold unitPrice at hsmall' hB
  linarith only [hA,hB,hsmall',hl]

end FromZero.Leaf
