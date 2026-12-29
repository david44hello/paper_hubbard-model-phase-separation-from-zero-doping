-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ExteriorGain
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

def ExteriorLaw (d : Dim) (D₀ : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ α : ℝ, 0 < α ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
    ∀ M : ℕ, 20 ≤ M → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
      ∀ m : ℝ, supportAt d U b m → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D₀ U Z →
        ∀ G : Layout d L, rangeOf G M k U S → Prescribed G →
          exteriorGain G Z U b c m α η K γ

theorem radius_of_exterior (h : ExteriorLaw d D₀) : RadiusLaw d D₀ := by
  obtain ⟨b₀,hb₀,α,hα,h⟩ := h
  refine ⟨b₀,hb₀,α,hα,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt hb₀.2⟩
  obtain ⟨K,γ,hK,hγ,he⟩ := h b hb
  refine ⟨K,γ,hK,hγ,?_⟩
  intro M hM c hc
  have hδ := slack_pos d hb.1 hα
  filter_upwards [eventually_ge_atTop (1:ℝ),he M hM c hc] with S hS he
  filter_upwards [he,gain_choice d hb' M hS hδ,Patch.void_law d D₀ M hM hS hδ,
    initial_exists d,eventually_gt_atTop (0:ℝ)] with U he hg hv hd hu
  intro m hm k η hη
  filter_upwards [he m hm k (η/2) (half_pos hη),hv (η/2) (half_pos hη)] with L he hv
  intro inst Z hz G hG hp
  have hs : rangeOf G M G.k U S := ⟨hG.1,hG.2.1,rfl,hG.2.2.2⟩
  obtain ⟨h₁,h₂⟩ := hg m hm L G hs
  exact radius_from_exterior hz hu hG.1 hb' hα hd hm h₁ h₂
    (hv Z hz G hs b c) (he Z hz G hG hp)

theorem main_of_exterior (h : ∀ d, ExteriorLaw d (setupFor d)) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 :=
  main_of_radius fun d => radius_of_exterior (h d)

end FromZero.Patch
