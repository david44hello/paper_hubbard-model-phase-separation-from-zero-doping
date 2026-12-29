-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.VoidEstimate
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

variable {K γ α m : ℝ}

def priceSlack (d : Dim) (b α : ℝ) := min (1/120) (unitPrice d b α / 2)

/-- A fixed charge profile must work for every allowed radius. The
region over which the energy is summed includes the whole exterior
of the displaced void core. The chemical potential changes only on I. -/
def exteriorGain (G : Layout d L) (Z : Potential d L) (U b c m α η K γ : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1, ∀ u : Draw d G.q,
    ∃ g : V d L → ℝ, (∀ a, 0 ≤ g a) ∧
    (∀ a ∈ eligible G t, g a ≤ 2 * G.scale U 0 ^ d.toNat) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M → ∃ I : SetOfSites d L, NearDense G t r I ∧
      6 * unitPrice d b α * area G U t ψ + γ * ∑ a ∈ earns G t r, g a ≤
      energy Z U (mZero d U) (pureState (d := d) ψ hn) (Low.translated (voidCore G t) u)ᶜ +
      pressure d U b m * regionVol (d := d) U I -
      (m-mZero d U) * expect (chargeOp (d := d) I) ψ +
      chargePrice G t r U (priceTarget d b α) K g +
      priceSlack d b α * (pairs G U t ψ + path G U b c t ψ) + η * volume d U L

lemma slack_pos (d : Dim) (hb : 0 < b) (hα : 0 < α) :
    0 < priceSlack d b α := by
  unfold priceSlack unitPrice
  positivity

lemma combine_cuts {a v j l z u y w p q e g δ t : ℝ}
    (ha : 0 ≤ a) (hj : 0 ≤ j) (hl : 0 ≤ l) (hd : δ ≤ 1/120) (ht : δ ≤ t/2)
    (hs : u + y = z) (hv : -e ≤ u + δ * (a+l+j))
    (hI : v ≤ -p + q + δ*a + δ*l)
    (he : 6*t*a + g ≤ y + p - q + w + δ*(l+j) + e) :
    5*t*a + v + g ≤ z + 1/40*(l+j) + 2*e + w := by
  linarith only [hs,hv,hI,he,mul_le_mul_of_nonneg_right hd hl,
    mul_le_mul_of_nonneg_right hd hj,mul_le_mul_of_nonneg_right ht ha,hj]

theorem radius_from_exterior (hz : Applies D₀ U Z) (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hα : 0 < α)
    (hder : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (hm : supportAt d U b m)
    (hprice : pressure d U b m * volumeFee G U ≤ priceSlack d b α)
    (hpair : (m-mZero d U) * crossFactor d ≤ priceSlack d b α * (polaronR d U ^ 2 * U))
    (hv : VoidEstimate G Z U b c (priceSlack d b α) (η/2))
    (he : exteriorGain G Z U b c m α (η/2) K γ) :
    radiusBound G Z U b c m α η K γ := by
  intro h hh t ht ψ hψ hsup hn
  obtain ⟨u,hu'⟩ := hv h hh t ht ψ hψ hsup hn
  obtain ⟨g,hg₀,hcap,hr⟩ := he h hh t ht ψ hψ hsup hn u
  refine ⟨g,hg₀,hcap,?_⟩
  intro r hr₀ hM
  obtain ⟨I,hi,hgain⟩ := hr r hr₀ hM
  have hI := full_gain_small hu hg hb hder hm hprice hpair (slack_pos d hb.1 hα).le
    ht hh hψ hn hsup hi hr₀ hM
  have hs := (split_energy Z U (mZero d U) (pureState (d := d) ψ hn)
    (Low.translated (voidCore G t) u)).trans (pure_grand hz.2.2.1 hu hh hψ hn)
  obtain ⟨ha,hj,hl⟩ := costs_nonneg G hu b c t ψ
  rw [neg_mul] at hI
  rw [show η * volume d U L = 2 * (η/2 * volume d U L) by ring]
  exact combine_cuts ha hj hl (min_le_left _ _) (min_le_right _ _) hs hu' hI hgain

end FromZero.Patch
