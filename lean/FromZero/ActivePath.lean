-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstComponent
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

variable {π τ P : Pairs A} {H : Finset A}

/-! ## Activation along a nontrivial component -/

omit [DecidableEq A] in
/-- A vertex without an incident edge forms a singleton component. -/
lemma exists_linked_of_component_card_ne_one
    (hn : (component π τ u).card ≠ 1) :
    ∃ v, linked π τ u v := by
  by_contra h
  apply hn
  refine Finset.card_eq_one.mpr ⟨u,?_⟩
  ext v
  rw [Finset.mem_singleton]
  constructor
  · intro hv
    rcases (mem_component_iff.mp hv).cases_head with he|⟨w,hw,_⟩
    · subst v
      rfl
    · exact (h ⟨w,hw⟩).elim
  · rintro rfl
    exact self_mem_component

omit [DecidableEq A] in
/-- Every vertex of a nontrivial component is active in any set
containing the entire component. The incident edge can come from
either original matching. -/
lemma touch_of_nontrivial_component_subset {v : Defect A} {T : Config A}
    (hu : u ∈ component π τ v) (hn : (component π τ v).card ≠ 1)
    (ht : component π τ v ⊆ T) :
    touch u T π τ := by
  rw [← component_eq_of_mem hu] at hn
  obtain ⟨w,hw⟩ := exists_linked_of_component_card_ne_one hn
  have hw' := ht ((mem_component_iff_of_linked hw).mp hu)
  refine ⟨ht hu,?_⟩
  exact hw.imp (fun he => ⟨w,hw',he⟩) (fun he => ⟨w,hw',he⟩)

/-- At most one selected mark has a component containing the given
defect. If this component is nontrivial, the first growth contains
both the defect and an incident partner. -/
lemma selected_paths_le_touch (hπ : Valid X π) (hτ : Valid X τ)
    (hP : P ⊆ π) (hH : H ⊆ marks X π) (u : Defect A) :
    (∑ x ∈ H, ind (u ∈ component π τ (false,x) ∧
      (component π τ (false,x)).card ≠ 1)) ≤
        ind (touch u (firstSet π τ (seedSet P H)) π τ) := by
  by_cases h : ∃ x ∈ H, u ∈ component π τ (false,x)
  · obtain ⟨x,hx,hu⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx]
    · apply ind_mono
      intro hp
      exact touch_of_nontrivial_component_subset hp.1 hp.2
        (seeded_mark_component_subset_grow (τ := τ) hπ hP hx)
    · intro y hy hne
      have hyu : u ∉ component π τ (false,y) := by
        intro hv
        have he := component_eq_of_mem hv
        have hf := component_eq_of_mem hu
        exact hne (mark_component_injOn hπ hτ (hH hy) (hH hx)
          (he.symm.trans hf))
      simp [ind,hyu]
  · refine le_trans ?_ (ind_nonnegative _)
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x hx
    have hu : u ∉ component π τ (false,x) :=
      fun hv => h ⟨x,hx,hv⟩
    simp [ind,hu]

/-! ## Averaging the selected paths -/

/-- With both matchings and the pair seeds fixed, the marginal
single-seed weight of nontrivial paths through a defect is bounded
by its probability of activation in the first growth. -/
lemma pathWeight_le_touch_average (hπ : Valid X π) (hτ : Valid X τ)
    (hP : P ⊆ π) {s : A → ℝ}
    (hs : ∀ x, s x ∈ Set.Icc (0:ℝ) (1/2)) (u : Defect A) :
    pathWeight s u X π τ ≤
      ∑ H ∈ (marks X π).powerset, bernoulli s (marks X π) H *
        ind (touch u (firstSet π τ (seedSet P H)) π τ) := by
  rw [pathWeight,← bernoulli_sum_selected s
    (fun x => ind (u ∈ component π τ (false,x) ∧
      (component π τ (false,x)).card ≠ 1)) (marks X π)]
  refine Finset.sum_le_sum fun H hH =>
    mul_le_mul_of_nonneg_left ?_ (bernoulli_nonneg hs _ _)
  exact selected_paths_le_touch hπ hτ hP (Finset.mem_powerset.mp hH) u

/-- The expected single-seed weight of nontrivial open paths
containing a specified defect is bounded by its initial activation
probability. This is the path contribution to the active bound in
Lemma 5.2 and Proposition 5.3. -/
theorem pathWeight_le_startActive (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) (u : Defect A) :
    two W X (pathWeight W.seed.single u X) ≤ startActive W X u := by
  rw [startActive,started_eq_two_seed]
  refine two_mono_valid hw hs ha fun π hπ τ hτ => ?_
  apply le_bernoulli_average
  · intro p
    exact hs.2 p.1 p.2
  · intro P hP
    exact pathWeight_le_touch_average hπ hτ hP hs.1 u

end Match

end FromZero
