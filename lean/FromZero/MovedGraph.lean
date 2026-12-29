-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalMove
public import FromZero.PathStructure
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

/-! ## Relabeling edges and paths -/

omit [Fintype A] in
lemma movePair_mem_movePairs (u : Defect A) (z : A) (π : Pairs A) (p : A × A) :
    movePair u z p ∈ movePairs u z π ↔ p ∈ π := by
  rw [movePairs_eq_image]
  constructor
  · intro hp
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hp
    have hqp : q = p := (movePair_involutive u z).injective he
    exact hqp ▸ hq
  · intro hp
    exact Finset.mem_image_of_mem (movePair u z) hp

/- A move preserves both orientations of an incident edge. -/
omit [Fintype A] in
lemma move_incident (u : Defect A) (z : A) (π : Pairs A) (v w : Defect A) :
    incident (movePairs u z π) (move u z v) (move u z w) ↔
      incident π v w := by
  have h (a b : Defect A) :
      (a.1 = false ∧ b.1 = true ∧
        (moveSite u z a.1 a.2, moveSite u z b.1 b.2) ∈ movePairs u z π) ↔
      (a.1 = false ∧ b.1 = true ∧ (a.2, b.2) ∈ π) := by
    refine and_congr_right fun ha => and_congr_right fun hb => ?_
    rw [ha, hb]
    exact movePair_mem_movePairs u z π (a.2, b.2)
  exact or_congr (h v w) (h w v)

omit [Fintype A] in
lemma move_linked (u : Defect A) (z : A) (π τ : Pairs A) (v w : Defect A) :
    linked (movePairs u z π) (movePairs u z τ) (move u z v) (move u z w) ↔
      linked π τ v w := by
  exact or_congr (move_incident u z π v w) (move_incident u z τ v w)

omit [Fintype A] in
lemma move_path_of_path (u : Defect A) (z : A) {π τ : Pairs A} {v w : Defect A}
    (h : Relation.ReflTransGen (linked π τ) v w) :
    Relation.ReflTransGen (linked (movePairs u z π) (movePairs u z τ))
      (move u z v) (move u z w) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    exact .tail ih ((move_linked u z π τ _ _).mpr he)

/- Reachability is invariant under simultaneous relabeling of the two
matchings and the endpoints. -/
omit [Fintype A] in
lemma move_path (u : Defect A) (z : A) (π τ : Pairs A) (v w : Defect A) :
    Relation.ReflTransGen (linked (movePairs u z π) (movePairs u z τ))
      (move u z v) (move u z w) ↔
    Relation.ReflTransGen (linked π τ) v w := by
  constructor
  · intro h
    simpa only [movePairs_involutive u z _, move_involutive u z _] using
      move_path_of_path u z h
  · exact move_path_of_path u z

/- Relabeling carries each connected component onto the component of
the relabeled starting defect. -/
lemma move_component (u : Defect A) (z : A) (π τ : Pairs A) (v : Defect A) :
    component (movePairs u z π) (movePairs u z τ) (move u z v) =
      (component π τ v).image (move u z) := by
  ext w
  rw [mem_image_move, mem_component_iff, mem_component_iff]
  simpa only [move_involutive u z w] using
    move_path u z π τ v (move u z w)

/-! ## Relabeling growth, rules and contact events -/

omit [Fintype A] in
private lemma exists_mem_image_move (u : Defect A) (z : A) (T : Config A)
    (P : Defect A → Prop) :
    (∃ v ∈ T.image (move u z), P v) ↔ ∃ v ∈ T, P (move u z v) := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨w, hw, h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨move u z v, Finset.mem_image_of_mem (move u z) hv, h⟩

theorem move_grow (u : Defect A) (z : A) (S V₀ : Config A) (π τ : Pairs A) :
    grow (S.image (move u z)) (V₀.image (move u z))
      (movePairs u z π) (movePairs u z τ) =
      (grow S V₀ π τ).image (move u z) := by
  ext w
  rw [mem_image_move]
  unfold grow
  rw [← Finset.image_sdiff _ _ (move_injective u z)]
  simp only [Finset.mem_union, Finset.mem_biUnion]
  rw [exists_mem_image_move]
  simp only [move_component, mem_image_move]

theorem move_rule_valid {X : Config A} {R : Rule A} (hr : R.valid X)
    (u : Defect A) (z : A) :
    (moveRule R u z).valid (X.image (move u z)) := by
  have ha (T : Config A) (h : allowed (X \ T)) :
      allowed (X.image (move u z) \ T.image (move u z)) := by
    rw [← Finset.image_sdiff _ _ (move_injective u z), allowed_image_move]
    exact h
  exact ⟨Finset.image_subset_image (f := move u z) hr.1,
    Finset.image_subset_image (f := move u z) hr.2.1,
    ha R.S hr.2.2.1, ha R.prior hr.2.2.2⟩

omit [Fintype A] in
lemma move_hits (u : Defect A) (z : A) (v : Defect A) (T : Config A)
    (π : Pairs A) :
    hits (movePairs u z π) (move u z v) (T.image (move u z)) ↔
      hits π v T := by
  unfold hits
  rw [exists_mem_image_move]
  simp only [move_incident]

omit [Fintype A] in
theorem move_touch (u : Defect A) (z : A) (v : Defect A) (T : Config A) (π τ : Pairs A) :
    touch (move u z v) (T.image (move u z)) (movePairs u z π) (movePairs u z τ) ↔
      touch v T π τ := by
  simp only [touch, mem_image_move, move_involutive u z v, move_hits]

end FromZero.Match
