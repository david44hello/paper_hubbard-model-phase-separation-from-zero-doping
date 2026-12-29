-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SumLevels
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}
variable {t : G.Record} {i : ℕ} {δ a : ℝ}
open ChainRate
variable {k c₄ : ℝ}

def tolerance (r : ℕ) (c₄ : ℝ) :=
  min (c₄ / (3+c₄) / multiplier r) ((1/2)/multiplier r)

def maxSteep (r : ℕ) (k A c₄ : ℝ) :=
  min 1 (tolerance r c₄ * k / A)

def budgetRate (d : Dim) (r : ℕ) (A : ℝ) :=
  max A (2 * multiplier r * (2 / rhoStarConst d) * A)

lemma mult_pos (r : ℕ) : 0 < multiplier r := by unfold multiplier; positivity

lemma tol_pos (r : ℕ) (hc : 0 < c₄) : 0 < tolerance r c₄ := by
  have h := mult_pos r
  unfold tolerance
  positivity

lemma maxSteep_unit (r : ℕ) (hk : 0 < k) (hA : 0 < A) (hc : 0 < c₄) :
    maxSteep r k A c₄ ∈ Set.Ioc (0:ℝ) 1 := by
  have h := tol_pos r hc
  exact ⟨lt_min zero_lt_one (by positivity),min_le_left _ _⟩

lemma tolerance_le (r : ℕ) (hc : 0 < c₄) :
    multiplier r * tolerance r c₄ * (3+c₄) ≤ c₄ ∧ multiplier r * tolerance r c₄ ≤ 1/2 :=
  ⟨(le_div_iff₀ (by positivity : 0 < 3 + c₄)).mp
    ((le_div_iff₀' (mult_pos r)).mp (min_le_left _ _)),
    (le_div_iff₀' (mult_pos r)).mp (min_le_right _ _)⟩

lemma effects_eventual (d : Dim) (hK : 0 ≤ K) (hb : 0 < b) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop, ∀ (U : ℝ) (L : ℕ) [NeZero L] (G : Layout d L),
      S ≤ G.scale U 0 → G.growth U → effectsSmall G U b c K δ :=
  next_scale_decay d hK hb hc d.toNat (div_pos hδ (by positivity))

end FromZero.Record
