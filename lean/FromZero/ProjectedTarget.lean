-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProjectedGain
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

def ProjectedLaw (d : Dim) (D₀ : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ α : ℝ, 0 < α ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
    ∀ M : ℕ, 20 ≤ M → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
      ∀ m : ℝ, supportAt d U b m → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D₀ U Z →
        ∀ G : Layout d L, rangeOf G M k U S → Prescribed G →
          projectedGain G Z U b c m α η K γ

theorem exterior_law (h : ProjectedLaw d (setupFor d)) : ExteriorLaw d (setupFor d) := by
  obtain ⟨b₀,hb₀,α,hα,h⟩ := h
  refine ⟨b₀,hb₀,α,hα,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt hb₀.2⟩
  obtain ⟨K,γ,hK,hγ,he⟩ := h b hb
  refine ⟨K,γ,hK,hγ,?_⟩
  intro M hM c hc
  have hδ := slack_pos d hb.1 hα
  filter_upwards [eventually_ge_atTop (1:ℝ),he M hM c hc] with S hS he
  filter_upwards [he,affordable_eventually d (setupFor d) M hS
    (by positivity : 0 < priceSlack d b α / 6),setup_available d,radius_large d,
    initial_bounds d,eventually_ge_atTop (24:ℝ)] with U he hq hav hr hμ hu
  intro m hm k η hη
  filter_upwards [he m hm k η hη] with L he
  intro inst Z hz G hg hp
  exact exterior_of_projected hz hu hr hav hμ.1.1 hg.1
    (hq L G ⟨hg.1,hg.2.1,rfl,hg.2.2.2⟩) hα hb' (he Z hz G hg hp)

theorem main_of_projected (h : ∀ d, ProjectedLaw d (setupFor d)) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 :=
  main_of_exterior fun d => exterior_law (h d)

end FromZero.Patch
