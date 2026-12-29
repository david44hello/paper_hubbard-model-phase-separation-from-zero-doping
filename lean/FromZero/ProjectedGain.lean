-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProjectExterior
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
variable {G : Layout d L} {t : G.Record} {D₀ : Setup} {b c δ S η m : ℝ} {M h : ℕ}
    {I : SetOfSites d L} {u : Draw d G.q} {n : ℕ} {P₀ : Recorded d L n}

variable {K γ α : ℝ}

/-- Comparison after filling the displaced void and recording every
doublon. Both the state and the record precede all radius choices. -/
def projectedGain (G : Layout d L) (Z : Potential d L) (U b c m α η K γ : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1, ∀ u : Draw d G.q,
    let A := voidSide G t u
    let f := filled A (pureState (d := d) ψ hn)
    ∀ n : ℕ, ∀ P₀ : Recorded d L n, f.RecordedBy P₀ →
    ∃ g : V d L → ℝ, (∀ a, 0 ≤ g a) ∧
    (∀ a ∈ eligible G t, g a ≤ 2 * G.scale U 0 ^ d.toNat) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M → ∃ I : SetOfSites d L, NearDense G t r I ∧
      7 * unitPrice d b α * area G U t ψ + γ * ∑ a ∈ earns G t r, g a ≤
      box Z U m f I + pressure d U b m * regionVol (d := d) U I +
      Restore.projectedEnergy P₀ U (exchangeDensity d.toNat) (mZero d U) (I ∪ A)ᶜ +
      chargePrice G t r U (priceTarget d b α) K g +
      priceSlack d b α / 2 * (pairs G U t ψ + path G U b c t ψ) + η * volume d U L

theorem exterior_of_projected (hz : Applies D₀ U Z) (hu : 24 ≤ U) (hR : 1 ≤ polaronR d U)
    (hav : available d D₀ U) (hμ : 0 ≤ mZero d U)
    (hg : standard G U) (hq : affordable G D₀ U (priceSlack d b α / 6))
    (hα : 0 < α) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (he : projectedGain G Z U b c m α η K γ) :
    exteriorGain G Z U b c m α η K γ := by
  intro h hh t ht ψ hψ hs hn u
  have hp := slack_pos d hb.1 hα
  obtain ⟨n,R,hrec⟩ := ExactHubbard.Leaf.recorded_exists
    (filled (voidSide G t u) (pureState (d := d) ψ hn))
  obtain ⟨g,hg₀,hcap,hg'⟩ := he h hh t ht ψ hψ hs hn u n R hrec
  refine ⟨g,hg₀,hcap,?_⟩
  intro r hr hm
  obtain ⟨I,hi,hgain⟩ := hg' r hr hm
  refine ⟨I,hi,?_⟩
  have h₁ := project_exterior hz hu hR hav hμ hg hq (by positivity) hb ht hh hψ hn hs
    hrec hi hr hm m
  have ha := (costs_nonneg G (by linarith : 0 < U) b c t ψ).1
  have h₂ := mul_le_mul_of_nonneg_right (show priceSlack d b α ≤ unitPrice d b α / 2 from
    min_le_right _ _) ha
  dsimp only [voidSide] at hgain h₁
  linarith only [hgain,h₁,h₂,mul_nonneg hp.le ha]

end FromZero.Patch
