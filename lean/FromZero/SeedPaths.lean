-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PathStructure
public import FromZero.SeedGain
public import FromZero.Split
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A]
variable {X : Config A} {π τ P : Pairs A} {H : Finset A}

/-! ## Coverage of the seeded components -/

/-- Every old matching edge survives the restriction or has both
endpoints in the seed set. Injectivity on doublons identifies the
selected pair responsible for a deleted edge. -/
lemma pair_kept_or_seeded (hπ : Valid X π) (hP : P ⊆ π)
    (H : Finset A) {p : A × A} (hp : p ∈ π) :
    p ∈ (π.filter fun q => (true,q.2) ∉ seedSet P H) ∨
      ((false,p.1) ∈ seedSet P H ∧ (true,p.2) ∈ seedSet P H) := by
  by_cases hd : (true,p.2) ∈ seedSet P H
  · refine .inr ⟨?_,hd⟩
    have hy : p.2 ∈ doubles (seedSet P H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
    rw [doubles_seedSet] at hy
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hy
    have hqp : q = p := hπ.2.2.1 (hP hq) hp he
    subst q
    have hx : p.1 ∈ holes (seedSet P H) := by
      rw [holes_seedSet]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst hq)
    exact (Finset.mem_filter.mp hx).2
  · exact .inl (Finset.mem_filter.mpr ⟨hp,hd⟩)

/-- A linked step either survives the restriction or ends at a seed.
All edges of the second matching survive. -/
lemma linked_filter_or_seeded (hπ : Valid X π) (hP : P ⊆ π)
    (H : Finset A) {u v : Defect A} (he : linked π τ u v) :
    linked (π.filter fun p => (true,p.2) ∉ seedSet P H) τ u v ∨
      v ∈ seedSet P H := by
  rcases v with ⟨b,y⟩
  rcases he with (⟨hu,hv,hp⟩|⟨hv,hu,hp⟩)|ht
  · rcases pair_kept_or_seeded hπ hP H hp with hk|hs
    · exact .inl (.inl (.inl ⟨hu,hv,hk⟩))
    · change b = true at hv
      subst b
      exact .inr hs.2
  · rcases pair_kept_or_seeded hπ hP H hp with hk|hs
    · exact .inl (.inl (.inr ⟨hv,hu,hk⟩))
    · change b = false at hv
      subst b
      exact .inr hs.1
  · exact .inl (.inr ht)

/-- The first growth covers the entire original component of every
seed. Along an original path, keep a surviving path from some seed.
After crossing a deleted edge, restart at its far endpoint. -/
lemma seeded_component_subset_grow (hπ : Valid X π) (hP : P ⊆ π)
    {u : Defect A} (hu : u ∈ seedSet P H) :
    component π τ u ⊆ grow (seedSet P H) ∅
      (π.filter fun p => (true,p.2) ∉ seedSet P H) τ := by
  let ρ := π.filter fun p => (true,p.2) ∉ seedSet P H
  have reach {v : Defect A}
      (h : Relation.ReflTransGen (linked π τ) u v) :
      ∃ w ∈ seedSet P H, v ∈ component ρ τ w := by
    induction h with
    | refl => exact ⟨u,hu,self_mem_component⟩
    | tail _ he ih =>
      rcases linked_filter_or_seeded hπ hP H he with hk|hs
      · obtain ⟨w,hw,hc⟩ := ih
        exact ⟨w,hw,(mem_component_iff_of_linked hk).mp hc⟩
      · exact ⟨_,hs,self_mem_component⟩
  intro v hv
  obtain ⟨w,hw,hc⟩ := reach (mem_component_iff.mp hv)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨w,Finset.mem_sdiff.mpr ⟨hw,Finset.notMem_empty _⟩,hc⟩)

/-- The original open path of each selected single mark is covered
by the first growth, for every choice of the pair seeds. -/
lemma seeded_mark_component_subset_grow (hπ : Valid X π) (hP : P ⊆ π)
    {x : A} (hx : x ∈ H) :
    component π τ (false,x) ⊆ grow (seedSet P H) ∅
      (π.filter fun p => (true,p.2) ∉ seedSet P H) τ := by
  have hh : x ∈ holes (seedSet P H) := by
    rw [holes_seedSet]
    exact Finset.mem_union_left _ hx
  exact seeded_component_subset_grow hπ hP (Finset.mem_filter.mp hh).2

/-- A shared doublon would identify the two components and hence
their initial marks. -/
lemma mark_component_doubles_disjoint (hπ : Valid X π) (hτ : Valid X τ)
    (hH : H ⊆ marks X π) :
    (H : Set A).PairwiseDisjoint
      (fun x => doubles (component π τ (false,x))) := by
  intro x hx y hy hxy
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have he := component_eq_of_mem (Finset.mem_filter.mp hz).2
  have hf := component_eq_of_mem (Finset.mem_filter.mp hz').2
  exact hxy (mark_component_injOn hπ hτ (hH hx) (hH hy)
    (he.symm.trans hf))

/-- Deterministic seeded path coverage in Corollary 4.2. The doublons
on the original paths of the selected marks are counted without
multiplicity and all belong to the first growth. -/
theorem seeded_paths_card_le (hπ : Valid X π) (hτ : Valid X τ)
    (hP : P ⊆ π) (hH : H ⊆ marks X π) :
    (∑ x ∈ H, (doubles (component π τ (false,x))).card) ≤
      (doubles (grow (seedSet P H) ∅
        (π.filter fun p => (true,p.2) ∉ seedSet P H) τ)).card := by
  rw [← Finset.card_biUnion (mark_component_doubles_disjoint hπ hτ hH)]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
  have hc := seeded_mark_component_subset_grow (τ := τ) hπ hP hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hc (Finset.mem_filter.mp hz).2⟩

/-! ## Independent seed averages -/

section Bernoulli

variable {ι : Type} [DecidableEq ι]

/-- The expected sum of the costs of the selected coordinates is
the sum of the costs weighted by their individual marginals. -/
theorem bernoulli_sum_selected (f g : ι → ℝ) (D : Finset ι) :
    (∑ B ∈ D.powerset, bernoulli f D B * (∑ x ∈ B, g x)) =
      ∑ x ∈ D, f x * g x := by
  calc
    _ = ∑ B ∈ D.powerset, ∑ x ∈ D,
        (if x ∈ B then bernoulli f D B else 0) * g x := by
      refine Finset.sum_congr rfl fun B hB => ?_
      simp only [ite_mul,zero_mul]
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hB),
        Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_mul,bernoulli_marginal f hx]

lemma le_bernoulli_average {f : ι → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) (1/2))
    {D : Finset ι} {g : Finset ι → ℝ} {c : ℝ}
    (h : ∀ B ⊆ D, c ≤ g B) :
    c ≤ ∑ B ∈ D.powerset, bernoulli f D B * g B := by
  calc
    c = ∑ B ∈ D.powerset, bernoulli f D B * c := by
      rw [← Finset.sum_mul,bernoulli_sum,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun B hB =>
      mul_le_mul_of_nonneg_left (h B (Finset.mem_powerset.mp hB))
        (bernoulli_nonneg hf D B)

end Bernoulli

/-- Average the deterministic coverage over the single marks with
both original matchings and the selected pairs held fixed. -/
theorem seeded_paths_expectation (hπ : Valid X π) (hτ : Valid X τ)
    (hP : P ⊆ π) {f : A → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) (1/2)) :
    (∑ x ∈ marks X π, f x * (doubles (component π τ (false,x))).card) ≤
      ∑ H ∈ (marks X π).powerset, bernoulli f (marks X π) H *
        ((doubles (grow (seedSet P H) ∅
          (π.filter fun p => (true,p.2) ∉ seedSet P H) τ)).card : ℝ) := by
  rw [← bernoulli_sum_selected f
    (fun x => ((doubles (component π τ (false,x))).card : ℝ)) (marks X π)]
  refine Finset.sum_le_sum fun H hH =>
    mul_le_mul_of_nonneg_left ?_ (bernoulli_nonneg hf _ _)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr
    (seeded_paths_card_le hπ hτ hP (Finset.mem_powerset.mp hH))

variable (W : Weights A)

/-- Exchange the independent second matching with the two finite
seed sums in `started`. The first matching is still the original
matching before deletion of its selected pairs. -/
theorem started_eq_two_seed (X : Config A)
    (f : Pairs A → Pairs A → Config A → ℝ) :
    started W X f =
      two W X (fun π τ =>
        ∑ P ∈ π.powerset, bernoulli (fun p => W.seed.pair p.1 p.2) π P *
          (∑ H ∈ (marks X π).powerset,
            bernoulli W.seed.single (marks X π) H *
              f π τ (grow (seedSet P H) ∅
                (π.filter fun p => (true,p.2) ∉ seedSet P H) τ))) := by
  unfold started startMean two
  simp_rw [Finset.mul_sum,← mul_assoc,mean_sum,mean_mul]

/-- The path term of Corollary 4.2 is bounded by the expected
doublon count in the seeded first growth. This comparison uses
only the two original independent matching draws and the seed
marginals. -/
theorem pathCost_le_started_doubles (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) :
    pathCost W X W.seed.single ≤
      started W X (fun _ _ T => ((doubles T).card : ℝ)) := by
  rw [pathCost,started_eq_two_seed]
  unfold two
  apply mean_mono_valid W hw hs ha false
  intro π hπ
  apply mean_mono_valid W hw hs ha false
  intro τ hτ
  apply le_bernoulli_average
  · intro p
    exact hs.2 p.1 p.2
  · intro P hP
    exact seeded_paths_expectation hπ hτ hP hs.1

/-- Specialization to the torus matching law. -/
theorem torus_pathCost_le_started_doubles {d : Dim} {L : ℕ} [NeZero L]
    {s : Seeds (V d L)} (hs : s.bounded)
    {X : Config (V d L)} (ha : allowed X) :
    pathCost (law (d := d) s) X s.single ≤
      started (law (d := d) s) X (fun _ _ T => ((doubles T).card : ℝ)) :=
  pathCost_le_started_doubles (law (d := d) s)
    (kernel_pos (n := d.toNat) (dist := distance (d := d))
      (fun _ _ => Real.sqrt_nonneg _)) hs ha

end Match

end FromZero
