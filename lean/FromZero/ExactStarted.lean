-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstComponent
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

/-! ## First growth with single seeds only -/

/-- If every selection rate vanishes, the empty subset carries
the entire Bernoulli average. -/
lemma bernoulli_average_of_zero {ι : Type} [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, p i = 0) (D : Finset ι)
    (g : Finset ι → ℝ) :
    (∑ P ∈ D.powerset, bernoulli p D P * g P) = g ∅ := by
  rw [Finset.sum_eq_single_of_mem (∅ : Finset ι)
    (Finset.mem_powerset.mpr (Finset.empty_subset D))]
  · simp [bernoulli,hp]
  intro P hP hne
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hz : bernoulli p D P = 0 := by
    unfold bernoulli
    refine Finset.prod_eq_zero (Finset.mem_powerset.mp hP hi) ?_
    rw [ite_eq_left hi,hp]
  rw [hz,zero_mul]

/-- With no selected pairs, the seed configuration consists precisely
of the selected holes. Every edge of the first matching survives,
so the first growth is the union of their original components. -/
lemma grow_seedSet_empty_pairs (π τ : Pairs A) (H : Finset A) :
    grow (seedSet ∅ H) ∅
      (π.filter fun p => (true,p.2) ∉ seedSet ∅ H) τ =
      H.biUnion (fun x => component π τ (false,x)) := by
  have hS : seedSet ∅ H = H.image (fun x => (false,x)) := by
    simp [seedSet]
  have hf : (π.filter fun p => (true,p.2) ∉ seedSet ∅ H) = π := by
    ext p
    simp [seedSet]
  rw [hf,hS]
  ext v
  rw [cluster_mem_grow,Finset.mem_biUnion]
  constructor
  · rintro ⟨b,hb,hv⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨x,hx,hv⟩
  · rintro ⟨x,hx,hv⟩
    exact ⟨(false,x),Finset.mem_image_of_mem (fun y => (false,y)) hx,hv⟩

/-- Integrate out the pair seeds before evaluating an arbitrary
observable of the two matchings and their first growth. -/
theorem started_eq_mark_components (hp : ∀ x y, W.seed.pair x y = 0)
    (X : Config A) (g : Pairs A → Pairs A → Config A → ℝ) :
    started W X g =
      two W X (fun π τ =>
        ∑ H ∈ (marks X π).powerset,
          bernoulli W.seed.single (marks X π) H *
            g π τ (H.biUnion (fun x => component π τ (false,x)))) := by
  rw [started_eq_two_seed]
  apply congrArg (two W X)
  funext π τ
  rw [bernoulli_average_of_zero
    (p := fun q : A × A => W.seed.pair q.1 q.2)
    (fun q => hp q.1 q.2) π]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [grow_seedSet_empty_pairs]

/-! ## Exact doublon count on the selected paths -/

/-- The components of distinct marks have disjoint doublon sets.
Consequently the doublon count of their union is additive. -/
lemma mark_components_doubles_card {π τ : Pairs A} {H : Finset A}
    (hπ : Valid X π) (hτ : Valid X τ) (hH : H ⊆ marks X π) :
    (doubles (H.biUnion (fun x => component π τ (false,x)))).card =
      ∑ x ∈ H, (doubles (component π τ (false,x))).card := by
  have he : doubles (H.biUnion (fun x => component π τ (false,x))) =
      H.biUnion (fun x => doubles (component π τ (false,x))) := by
    ext y
    simp only [doubles,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_biUnion]
  rw [he,Finset.card_biUnion (mark_component_doubles_disjoint hπ hτ hH)]

/-- For fixed valid matchings, averaging the exact doublon count
over the selected marks gives the sum of the individual path costs
weighted by their single seed rates. -/
theorem mark_components_doubles_expectation {π τ : Pairs A}
    (hπ : Valid X π) (hτ : Valid X τ) (s : A → ℝ) :
    (∑ H ∈ (marks X π).powerset, bernoulli s (marks X π) H *
      ((doubles (H.biUnion (fun x => component π τ (false,x)))).card : ℝ)) =
      ∑ x ∈ marks X π, s x * (doubles (component π τ (false,x))).card := by
  rw [← bernoulli_sum_selected s
    (fun x => ((doubles (component π τ (false,x))).card : ℝ)) (marks X π)]
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [mark_components_doubles_card hπ hτ (Finset.mem_powerset.mp hH),
    Nat.cast_sum]

/-- The exact first-growth identity for Proposition 5.3 and
Lemma 5.2. When pair seed rates vanish, the expected number of
doublons in the first growth equals the single-seed path cost. -/
theorem started_doubles_exact (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X)
    (hp : ∀ x y, W.seed.pair x y = 0) :
    started W X (fun _ _ T => (doubles T).card) =
      pathCost W X W.seed.single := by
  refine le_antisymm ?_ (pathCost_le_started_doubles W hw hs ha)
  rw [started_eq_mark_components hp,pathCost]
  unfold two
  apply mean_mono_valid W hw hs ha false
  intro π hπ
  apply mean_mono_valid W hw hs ha false
  intro τ hτ
  exact (mark_components_doubles_expectation hπ hτ W.seed.single).le

end FromZero.Match
