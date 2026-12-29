-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Tracks
public import FromZero.StepProof
public import FromZero.ChargeTotals
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-- Choose one hole of a configuration whenever a hole exists. -/
def anchor {A : Type} [Fintype A] [DecidableEq A] (B : Config A) : Option A :=
  if h : (holes B).Nonempty then some h.choose else none

/-- Assign the entire cost of each anchored configuration to its chosen site. -/
def atAnchor {A : Type} [Fintype A] [DecidableEq A]
    (D : Finset (Config A)) (c : Config A → ℝ) (x : A) :=
  ∑ B ∈ D, if anchor B = some x then c B else 0

variable {A : Type} [Fintype A] [DecidableEq A]
    {D : Finset (Config A)} {c : Config A → ℝ}

/-- An anchored configuration contains the corresponding hole defect. -/
lemma anchor_spec {B : Config A} (hh : (holes B).Nonempty) :
    ∃ x : A, anchor B = some x ∧ (false,x) ∈ B := by
  refine ⟨hh.choose,by rw [anchor,dite_eq_left hh],?_⟩
  have hx : hh.choose ∈ holes B := hh.choose_spec
  exact (Finset.mem_filter.mp hx).2

lemma atAnchor_eq_sum_filter (x : A) :
    atAnchor D c x = ∑ B ∈ D.filter (fun B => anchor B = some x), c B := by
  rw [atAnchor,Finset.sum_filter]

lemma atAnchor_nonneg (hc : ∀ B ∈ D, 0 ≤ c B) (x : A) :
    0 ≤ atAnchor D c x := by
  rw [atAnchor_eq_sum_filter]
  exact Finset.sum_nonneg fun B hB => hc B (Finset.mem_filter.mp hB).1

/-- Summing over a set of sites counts each configuration anchored
in that set exactly once. This identity also holds for signed costs. -/
lemma sum_atAnchor (Q : Finset A) :
    (∑ x ∈ Q, atAnchor D c x) =
      ∑ B ∈ D.filter (fun B => ∃ x ∈ Q, anchor B = some x), c B := by
  unfold atAnchor
  rw [Finset.sum_comm,Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases h : ∃ x ∈ Q, anchor B = some x
  · rw [ite_eq_left h]
    obtain ⟨x,hx,he⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx]
    · exact ite_eq_left he
    intro y _ hy
    exact ite_eq_right (fun he' => hy (Option.some.inj (he'.symm.trans he)))
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun x hx => ite_eq_right (fun he => h ⟨x,hx,he⟩)

/-- Anchoring can discard the cost of configurations without holes,
and never increases the total nonnegative cost. -/
lemma atAnchor_total (hc : ∀ B ∈ D, 0 ≤ c B) :
    (∑ x, atAnchor D c x) ≤ ∑ B ∈ D, c B := by
  rw [sum_atAnchor]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun B hB _ => hc B hB

/-- A set containing all sites of a configuration with a hole
receives at least the entire cost of that configuration. -/
lemma atAnchor_covers (hc : ∀ B ∈ D, 0 ≤ c B) {B : Config A} (hb : B ∈ D)
    (hh : (holes B).Nonempty) {Q : Finset A} (hq : ∀ u ∈ B, u.2 ∈ Q) :
    c B ≤ ∑ x ∈ Q, atAnchor D c x := by
  obtain ⟨x,he,hx⟩ := anchor_spec hh
  have hxQ : x ∈ Q := hq (false,x) hx
  rw [sum_atAnchor]
  refine Finset.single_le_sum (f := c)
    (fun T hT => hc T (Finset.mem_filter.mp hT).1) ?_
  exact Finset.mem_filter.mpr ⟨hb,x,hxQ,he⟩

/-- The anchor depends only on the configuration. Its finite sum
therefore commutes with discounting and the initial expectation. -/
lemma atAnchor_discount {W : Weights A} {X : Config A} (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) (b : Config A → Rule A → ℝ) (x : A) :
    initialCost W X (discount W X (fun R => atAnchor D (fun B => b B R) x)) =
      atAnchor D (fun B => initialCost W X (discount W X (b B))) x := by
  simp_rw [atAnchor_eq_sum_filter]
  exact (initialCost_discount_sum hw hs ha
    (D.filter fun B => anchor B = some x) b).symm

end Match

end FromZero
