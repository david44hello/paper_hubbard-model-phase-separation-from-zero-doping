-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Activation
public import FromZero.TiltCost
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {B X T V₀ : Config A} {π ρ : Pairs A}
    {w : Pairs A → ℝ} {t q : Bool} {K : ℝ}

/-- A move needs a partner in one of the matchings. For an addition,
arrival at any one of the new defects already suffices. -/
def seen (B : Config A) (q : Bool) (I α β : Pairs A) (U : Config A) :=
  ∃ u ∈ B, u ∈ U ∧ (q = true → hits I u U ∨ hits α u U ∨ hits β u U)

def signal (B : Config A) (q : Bool) (p r α β : Pairs A) (U : Config A) :=
  ∃ u ∈ B, u ∈ U ∧ (q = true → touch u U p r ∨ touch u U α β)

def detects (Y B : Config A) (q : Bool) (w : Pairs A → ℝ) :=
  ∀ π ρ, Valid Y π → Valid Y ρ → w π ≠ w ρ →
    q = true → ∀ u ∈ B ∩ Y, ∃ v, linked π ρ u v

lemma detects_single {u : Defect A} (hl : DependsOn X ({u} ∩ X) w) :
    detects X {u} true w := by
  intro π ρ hπ hρ hn _ v hv
  obtain rfl := Finset.mem_singleton.mp (Finset.mem_inter.mp hv).1
  by_contra! he
  apply hn
  refine hl _ _ hπ hρ fun x hx y => ?_
  obtain rfl := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
  exact ⟨fun h => (he y (.inl h)).elim,fun h => (he y (.inr h)).elim⟩

omit [Fintype A] in
lemma seen_left {α β r : Pairs A} {U : Config A}
    (h : seen B q (innerPart T π) α β U) : signal B q π r α β U := by
  obtain ⟨u,hb,hu,hh⟩ := h
  refine ⟨u,hb,hu,fun hq => ?_⟩
  rcases hh hq with ⟨v,hv,hi⟩|hp
  · left
    refine ⟨hu,Or.inl ⟨v,hv,?_⟩⟩
    exact hi.imp (fun h => ⟨h.1,h.2.1,(Finset.mem_filter.mp h.2.2).1⟩)
      (fun h => ⟨h.1,h.2.1,(Finset.mem_filter.mp h.2.2).1⟩)
  exact Or.inr ⟨hu,hp⟩

omit [Fintype A] in
lemma seen_right {α β p : Pairs A} {U : Config A}
    (h : seen B q (innerPart T π) α β U) : signal B q p π α β U := by
  obtain ⟨u,hb,hu,hh⟩ := seen_left (r := p) h
  refine ⟨u,hb,hu,fun hq => ?_⟩
  rcases hh hq with h|h
  · exact Or.inl ⟨h.1,Or.symm h.2⟩
  exact Or.inr h

theorem detected_growth (hπ : Valid (X \ V₀) π) (hρ : Valid (X \ V₀) ρ)
    (hc : ClosedOn T π) (hn : w π ≠ w ρ) (hd : detects (X \ V₀) B q w)
    (hh : ¬Disjoint (grow (B ∩ (X \ V₀)) ∅ π ρ) T) :
    seen B q (innerPart T π) (outerPart T π) ρ (grow T V₀ (outerPart T π) ρ) := by
  obtain ⟨x,hx,ht⟩ := Finset.not_disjoint_iff.mp hh
  obtain ⟨u,hu,hc'⟩ := (cluster_mem_grow _ _ _ _).mp hx
  obtain ⟨hb,hy⟩ := Finset.mem_inter.mp hu
  have he := Finset.not_disjoint_iff.mpr ⟨x,hc',ht⟩
  refine ⟨u,hb,next_component hπ hρ hc he hy,fun hq => ?_⟩
  exact (next_partner hπ hρ hc he hy (hd _ _ hπ hρ hn hq _ hu)).2

def seenCost (W : Weights A) (X V₀ B : Config A) (q t : Bool)
    (T : Config A) (I α : Pairs A) :=
  mean W (X \ V₀) t fun ρ => ind (seen B q I α ρ (grow T V₀ α ρ))

theorem change_at_growth (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed (X \ V₀)) (hr : LocalRatio W (X \ V₀) B t K w)
    (hd : detects (X \ V₀) B q w)
    (U : Pairs A → Config A) (g : Config A → ℝ) (hg : ∀ T, |g T| ≤ 1)
    (hc : ∀ π, Valid (X \ V₀) π → ClosedOn (U π) π)
    (hl : ∀ π π', Valid (X \ V₀) π →
      (∀ u ∈ U π, ∀ v, incident π u v ↔ incident π' u v) → U π' = U π) :
    mean W (X \ V₀) t (fun π => (1-w π) * g (U π)) ≤
      K * mean W (X \ V₀) t (fun π =>
        seenCost W X V₀ B q t (U π) (innerPart (U π) π) (outerPart (U π) π)) := by
  unfold seenCost
  refine local_ratio_loss hw hs ha hr (fun π => g (U π)) (fun _ _ => hg _)
    (fun π ρ => ind (seen B q (innerPart (U π) π) (outerPart (U π) π) ρ
      (grow (U π) V₀ (outerPart (U π) π) ρ))) ?_ ?_
  · intro π ρ _ _
    unfold ind
    split <;> simp
  intro π ρ hπ hρ hn h
  have hh : ¬Disjoint (grow (B ∩ (X \ V₀)) ∅ π ρ) (U π) := by
    intro h'
    apply h
    exact congrArg g (hl _ _ hπ (focus_disjoint W t Finset.inter_subset_right hπ hρ _ h')).symm
  simp only [ind,ite_eq_left (detected_growth hπ hρ (hc _ hπ) hn hd hh),le_refl]

end FromZero.Match
