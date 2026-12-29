-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Tracks
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Match

/-- The action of a tracked route on any configuration preserves the
number of doubles and their membership outside the support. -/
lemma Tracks.doubles_invariants {A : Type} [Fintype A] [DecidableEq A] {Q : Finset A}
    {B X Y : Config A} {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    (h : Tracks Q B dist r X Y j f) (S : Config A) :
    (doubles (f S)).card = (doubles S).card ∧
    ∀ x ∉ Q, (x ∈ doubles (f S) ↔ x ∈ doubles S) := by
  induction h generalizing S with
  | refl => exact ⟨rfl,fun _ _ => Iff.rfl⟩
  | step u z hu hz _ _ _ _ ih =>
    obtain ⟨hc,ho⟩ := ih (S.image (move u z))
    refine ⟨hc.trans (doubles_card_move S u z),?_⟩
    intro x hx
    refine (ho x hx).trans ?_
    have hne (v : Defect A) (hv : v.2 ∈ Q) : (true,x) ≠ v := by
      rintro rfl
      exact hx hv
    have hfix : move u z (true,x) = (true,x) :=
      move_fixed_of_ne (hne u hu) (hne (u.1,z) hz)
    simp only [doubles,Finset.mem_filter,Finset.mem_univ,true_and,
      mem_image_move,hfix]

/-- If two finite sets agree outside `Q` and the first is at least
as large as the second, any difference costs a member of the first
set in `Q`. -/
private lemma ind_ne_le_sum_of_eq_outside {A : Type} {Q D E : Finset A}
    (hc : E.card ≤ D.card) (ho : ∀ x ∉ Q, (x ∈ D ↔ x ∈ E)) :
    ind (D ≠ E) ≤ ∑ x ∈ Q, ind (x ∈ D) := by
  have h₀ (x : A) (_ : x ∈ Q) := ind_nonnegative (x ∈ D)
  by_cases he : D = E
  · rw [show ind (D ≠ E) = 0 by simp [ind,he]]
    exact Finset.sum_nonneg h₀
  have hn : ¬ D ⊆ E :=
    fun hs => he (Finset.eq_of_subset_of_card_le hs hc)
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hn
  have hxQ : x ∈ Q := by
    by_contra hq
    exact hx' ((ho x hq).mp hx)
  simpa [ind,he,hx] using Finset.single_le_sum h₀ hxQ

/-- A change in the set of doubles requires a double in the support
at each endpoint of the tracked action. -/
theorem Tracks.double_change {A : Type} [Fintype A] [DecidableEq A] {Q : Finset A}
    {B X Y : Config A} {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    (h : Tracks Q B dist r X Y j f) (S : Config A) :
    ind (doubles S ≠ doubles (f S)) ≤ (∑ x ∈ Q, ind (x ∈ doubles S)) ∧
    ind (doubles S ≠ doubles (f S)) ≤ (∑ x ∈ Q, ind (x ∈ doubles (f S))) := by
  obtain ⟨hc,ho⟩ := h.doubles_invariants S
  constructor
  · exact ind_ne_le_sum_of_eq_outside hc.le fun x hx => (ho x hx).symm
  · rw [ne_comm]
    exact ind_ne_le_sum_of_eq_outside hc.symm.le ho

end Match

end FromZero
