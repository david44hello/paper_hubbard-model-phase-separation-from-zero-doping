-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SumLevels
public import FromZero.DebitSum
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
variable {k R c₄ : ℝ}

def seedPrice (G : Layout d L) (U b c ε c₄ a : ℝ) :=
  ∀ t ∈ leaves G, ∀ X, allowed (defects (d := d) X) → amp G U b c t X ≠ 0 →
    pathRatio d U b c ε G t X ≤ c₄ * penalty G U b c t X +
      a * ((Match.holes (defects (d := d) X)).card - (doubles (defects (d := d) X)).card : ℕ)

def chargeFits {d : Dim} (r : ℕ) (k A K c₄ c δ R : ℝ) :=
  A ≤ K ∧ K ≤ R ∧ 2 * multiplier r * (2 / rhoStarConst d) * K ≤ R ∧
  A*c/k ≤ δ ∧ multiplier r * δ * (3+c₄) ≤ c₄ ∧ multiplier r * δ ≤ 1/2

theorem branch_bound (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (hc₄ : 0 < c₄)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F) (hC : 0 ≤ C₀)
    (hk : 0 < k) (hδ : 0 < δ) (hfit : chargeFits (d := d) r k A K c₄ c δ R)
    (hs : 1 ≤ G.scale U 0) (hcost : cheap d B F C₀ U (G.scale U 0) δ)
    (hw : ∀ m : Mark, m ≠ .full → 1 ≤ seedNodeWeight G U b c 0 m)
    (hd : effectsSmall G U b c K δ)
    (hseed : seedPrice G U b c (C₀/U) c₄ (levelLoss R G U b c G.k))
    (ht : t ∈ leaves G) (hh : h ≤ torusSites d L)
    (hx : X.card = torusSites d L - h) (hamp : amp G U b c t X ≠ 0)
    (hsurf : surfaceControl G U b k t X) :
    multiplier r * accumulated G (debit G U b c (C₀/U) A B F) t X ≤
      c₄ * penalty G U b c t X + levelLoss R G U b c G.k * h := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hfit
  have hK := hA.trans h₁
  obtain ⟨ha,hcard⟩ := charge_allowed hh hx
  have he := div_nonneg hC hu.le
  have hm : 0 < multiplier r := by unfold multiplier; positivity
  have hprice := hseed t ht X ha hamp
  rw [hcard,Nat.add_sub_cancel_left] at hprice
  obtain ⟨hp,hj⟩ := costs_nn hu G b c t X
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hcost
  exact absorb_debit hm hδ hc₄ hp hj (mul_nonneg (levelLoss_nn hu (hK.trans h₂) G b c G.k)
    (Nat.cast_nonneg h)) h₅ h₆
    (top_rate hu hh hx t hK h₂ (by positivity) h₃ b c)
    (leading_sum hu hb hc hA hs hk hsurf hK h₁ hδ h₄ hd)
    (finePart_le hu hs hamp ha hF hδ hu₁ hu₂)
    (pathPart_le hu he hB hF hδ hu₃ hu₄ t X b c)
    hprice (debit_sum_le hu he hB hF ht hw)

theorem fits_price (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (hc₄ : 0 < c₄)
    (hA : 0 ≤ geomConst d r M C₀) (hB : 0 ≤ pathConst d r M F C₀ S)
    (hF : 0 ≤ fineCap d r M F C₀ b) (hC : 0 ≤ A)
    (hk : 0 < k) (hδ : 0 < δ)
    (hfit : chargeFits (d := d) r k (geomConst d r M C₀) K c₄ c δ R)
    (hs : 1 ≤ G.scale U 0)
    (hcost : cheap d (pathConst d r M F C₀ S) (fineCap d r M F C₀ b) A U (G.scale U 0) δ)
    (hw : ∀ m : Mark, m ≠ .full → 1 ≤ seedNodeWeight G U b c 0 m)
    (hd : effectsSmall G U b c K δ)
    (hseed : seedPrice G U b c (A/U) c₄ (levelLoss R G U b c G.k))
    (hsurf : ∀ t ∈ leaves G, ∀ X, allowed (defects (d := d) X) → amp G U b c t X ≠ 0 →
      surfaceControl G U b k t X) (hh : h ≤ torusSites d L) :
    FitsPrice G U b c₄ c (levelLoss R G U b c G.k) h
      (blockDebit G r U b c (A/U) C₀ M F S) := by
  intro t ht X hx hamp
  simp only [accumulated,blockDebit,← Finset.mul_sum]
  exact branch_bound hu hb hc hc₄ hA hB hF hC hk hδ hfit hs hcost hw hd hseed ht hh hx hamp
    (hsurf t ht X (charge_allowed hh hx).1 hamp)

end FromZero.Record
