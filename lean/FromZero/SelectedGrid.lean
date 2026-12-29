-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProjectedTarget
public import WeakExchange.LeafLaw
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Selected
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels

/-- Choose one base side before specifying the depth, target accuracy or
torus. This allows the dyadic period required by the spin measurements. -/
def Width (d : Dim) (S U : ℝ) (q : ℕ) :=
  0 < q ∧ (q:ℝ) / polaronR d U ∈ Set.Icc S (S+1)

lemma choose_width (d : Dim) {δ S U : ℝ} (hu : 0 < U) (hδ : δ ≤ 1/2)
    (hbig : 1 ≤ δ * polaronR d U) (hs : 1 ≤ S) :
    ∃ q : ℕ, Width d S U q ∧ CorrectPeriod (polaronR d U) δ q := by
  obtain ⟨q,hq,hp,h⟩ := WeakExchange.choose_period (HubbardSurface.polaronR_pos d hu) hδ hbig hs
  exact ⟨q,⟨hq,h⟩,hp⟩

/-- For each requested width S, fix the dyadic scale parameter before U.
At large U the interval contains a compatible side, and the bound holds
for every side in it with the required power of two as a divisor. -/
def ForWidths (d : Dim) (S : ℝ) (P : ℝ → ℕ → Prop) : Prop :=
  ∃ δ ∈ Set.Ioc (0:ℝ) (1/2), ∀ᶠ U : ℝ in atTop,
    (∃ q, Width d S U q ∧ CorrectPeriod (polaronR d U) δ q) ∧
    ∀ q, Width d S U q → CorrectPeriod (polaronR d U) δ q → P U q

/-- In particular we may always round upwards to the first compatible side. -/
theorem ForWidths.first {d : Dim} {S : ℝ} {P : ℝ → ℕ → Prop}
    (h : ForWidths d S P) :
    ∃ δ ∈ Set.Ioc (0:ℝ) (1/2), ∀ᶠ U : ℝ in atTop,
      ∃ q, Width d S U q ∧
        IsLeast {n : ℕ | 0 < n ∧ S ≤ (n:ℝ) / polaronR d U ∧
          CorrectPeriod (polaronR d U) δ n} q ∧ P U q := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with U hr hu
  obtain ⟨hex,ha⟩ := hr
  obtain ⟨hw,hp⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,hw,⟨⟨hw.1,hw.2.1,hp⟩,?_⟩,ha _ hw hp⟩
  intro n hn
  by_cases hle : n ≤ Nat.find hex
  · have hl := div_le_div_of_nonneg_right (Nat.cast_le.mpr hle)
      (HubbardSurface.polaronR_pos d hu).le
    exact Nat.find_min' hex ⟨⟨hn.1,hn.2.1,hl.trans hw.2.2⟩,hn.2.2⟩
  · exact (lt_of_not_ge hle).le

lemma ForWidths.pick {d : Dim} {S : ℝ} {P : ℝ → ℕ → Prop}
    (h : ForWidths d S P) : ∀ᶠ U : ℝ in atTop, ∃ q, Width d S U q ∧ P U q := by
  obtain ⟨_,_,hh⟩ := h.first
  filter_upwards [hh] with U hU
  obtain ⟨q,hw,_,hq⟩ := hU
  exact ⟨q,hw,hq⟩

def ProjectedLaw (d : Dim) (D₀ : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ α : ℝ, 0 < α ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
    ∀ M : ℕ, 20 ≤ M → ∀ c ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ForWidths d S fun U q =>
      ∀ m : ℝ, supportAt d U b m → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D₀ U Z →
        ∀ G : Layout d L, rangeOf G M k U S → Prescribed G → G.q = q →
          Patch.projectedGain G Z U b c m α η K γ

def LeafEstimate (d : Dim) (D : Setup) (a : Rate) (limit : ℝ → ℝ) (b₀ c c₆ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c₅ ∈ Set.Ioc (0:ℝ) (limit c₄),
    ∀ᶠ S : ℝ in atTop, ForWidths d S fun U q =>
      ∀ m : ℝ, supportAt d U b m → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
        ∀ G : Layout d L, rangeOf G M k U S → Prescribed G → G.q = q →
          LeafBound G Z U b c₅ m c c₆ C (errorAt a G U b c₅) η

def SmallCost (d : Dim) (D : Setup) (a : Rate) (b c₅ S U C : ℝ) (M q : ℕ) :=
  ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
    ∀ G : Layout d L, rangeOf G M k U S → Prescribed G → G.q = q → noContour G U b c₅ ∧
      ∀ h ≤ torusSites d L, (h:ℝ) ≤ upper d b * volume d U L →
      ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 → |grandCost Z U h ψ| ≤ δ * volume d U L →
        leafMean G U b c₅ ψ ≤ C * errorAt a G U b c₅ * h + η * volume d U L

def CostAt (d : Dim) (D : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ a lim, ProductGrid.Chain d D a lim ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c₅ ∈ Set.Ioc (0:ℝ) (lim c₄),
    ∀ᶠ S : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ForWidths d S fun U q => SmallCost d D a b c₅ S U C M q

def Estimates (d : Dim) (D : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ c c₆ : ℝ, 0 < c ∧ 0 < c₆ ∧
    ∃ a lim, ProductGrid.Chain d D a lim ∧ LeafEstimate d D a lim b₀ c c₆

end FromZero.Selected
