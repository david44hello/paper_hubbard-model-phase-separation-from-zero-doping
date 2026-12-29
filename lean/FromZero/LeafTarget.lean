-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedProof
public import FromZero.CleaningLaw
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {D : Setup} {a : Rate} {f g : ℝ → ℝ} {b₀ c c₆ : ℝ}

/-- A smaller steepness cap preserves the complete chain estimate,
including uniform decay over rounded widths. -/
lemma chain_min (h : ProductGrid.Chain d D a f) (hg : ∀ x, 0 < x → 0 < g x) :
    ProductGrid.Chain d D a (fun x => min (f x) (g x)) := by
  refine ⟨fun x hx => ⟨lt_min (h.1 x hx).1 (hg x hx),
    (min_le_left _ _).trans (h.1 x hx).2⟩,?_⟩
  intro b hb M hm c₄ hc₄ c₅ hc₅
  exact h.2 b hb M hm c₄ hc₄ c₅ ⟨hc₅.1,hc₅.2.trans (min_le_left _ _)⟩

lemma leaf_min (f : ℝ → ℝ) (h : ProductGrid.Leaf d D a g b₀ c c₆) :
    ProductGrid.Leaf d D a (fun x => min (f x) (g x)) b₀ c c₆ := by
  intro b hb
  obtain ⟨M,hm,y,hy,hl⟩ := h b hb
  exact ⟨M,hm,y,hy,fun c₄ hc₄ c₅ hc₅ =>
    hl c₄ hc₄ c₅ ⟨hc₅.1,hc₅.2.trans (min_le_right _ _)⟩⟩

/-- The remaining energy input is only the lower estimate on a
normalized state supported on a leaf. The constants here can be
chosen for the specified circuit and product grid. -/
def LeafTarget (d : Dim) (D : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ c c₆ : ℝ, 0 < c ∧ 0 < c₆ ∧
    ∃ lim : ℝ → ℝ, (∀ x, 0 < x → 0 < lim x) ∧
      ∀ᶠ R : ℝ in atTop, ProductGrid.Leaf d D (ChainRate.a d R) lim b₀ c c₆

theorem estimates_of_leaf (hl : LeafTarget d D) : Estimates d D := by
  obtain ⟨b₀,hb,c,c₆,hc,hc₆,g,hg,hleaf⟩ := hl
  obtain ⟨f,hchain⟩ := Contours.chain_rate d D
  obtain ⟨R,hR,hR'⟩ := (hchain.and hleaf).exists
  exact ⟨b₀,hb,c,c₆,hc,hc₆,ChainRate.a d R,_,chain_min hR hg,leaf_min f hR'⟩

theorem main_of_leaf (hl : ∀ d, LeafTarget d (setupFor d)) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 :=
  main_of_fixed_estimates fun d => estimates_of_leaf (hl d)

end FromZero
