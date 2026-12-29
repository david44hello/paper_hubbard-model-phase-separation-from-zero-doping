-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RadiusChoice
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

open WeakExchange.Absorb Clean HubbardCoexistence.Phys
variable {ψ : Vec d L} {K γ τ α : ℝ} {M r : ℕ}

def radiusBound (G : Layout d L) (Z : Potential d L) (U b c m α η K γ : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ t ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c t ψ → ‖ψ‖ = 1 →
    atRadius G t U (priceTarget d b α) K γ
      (5 * unitPrice d b α * area G U t ψ + gapCost d U b m * interiorVolume G U t)
      (grandCost Z U h ψ + 1/40*(pairs G U t ψ + path G U b c t ψ) + η*volume d U L)

def RadiusLaw (d : Dim) (D : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ α : ℝ, 0 < α ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
    ∀ M : ℕ, 20 ≤ M → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
      ∀ m : ℝ, supportAt d U b m → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
        ∀ G : Layout d L, rangeOf G M k U S → Prescribed G →
          radiusBound G Z U b c m α η K γ

theorem second_of_radius {D : Setup} (h : RadiusLaw d D) : SecondLaw d D := by
  obtain ⟨b₀,hb₀,α,hα,h⟩ := h
  refine ⟨b₀,hb₀,α,hα,?_⟩
  intro b hb
  obtain ⟨K,γ,hK,hγ,hr⟩ := h b hb
  obtain ⟨M,hM,hprice⟩ := choose_radius_range d hb.1 hα hK
  refine ⟨M,hM,?_⟩
  intro c hc
  filter_upwards [hr M hM c hc,eventually_ge_atTop (147456*K/γ)] with S hs hS
  filter_upwards [hs,eventually_gt_atTop (0:ℝ)] with U hs hu
  intro m hm k η hη
  filter_upwards [hs m hm k η hη] with L hl
  intro inst Z hz G hg hpr h hh t ht ψ hψ hsup hn
  have h₁ := hl Z hz G hg hpr h hh t ht ψ hψ hsup hn
  have h₂ := (div_le_iff₀' hγ).mp (hS.trans hg.2.2.2.1)
  rw [← hg.2.1] at hprice hM
  have h₃ := absorb_radius hu hM hn hK.le hγ.le (priceTarget_pos d hb.1 hα).le h₂ hprice h₁
  linarith only [h₃]

theorem main_of_radius (h : ∀ d, RadiusLaw d (setupFor d)) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 :=
  main_of_second fun d => second_of_radius (h d)

end FromZero.Leaf
