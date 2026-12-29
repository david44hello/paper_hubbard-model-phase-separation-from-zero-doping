-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Discount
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

variable {A : Type} [Fintype A]

/-! ## Reversing the open paths -/

/-- Interchanging the matchings preserves every connected component. -/
lemma component_swap (π τ : Pairs A) (u : Defect A) :
    component π τ u = component τ π u := by
  have he : linked π τ = linked τ π := by
    funext v w
    apply propext
    unfold linked
    exact or_comm
  ext v
  rw [mem_component_iff,mem_component_iff,he]

variable [DecidableEq A]
variable {X : Config A} {π τ : Pairs A} {x : A}

/-- The component starting at a π-mark has that mark as its unique
π-endpoint. Its τ-endpoint agrees with it exactly on a singleton. -/
lemma mark_path_endpoints (hπ : Valid X π) (hτ : Valid X τ)
    (hx : x ∈ marks X π) :
    let D := component π τ (false,x)
    marks X π ∩ holes D = {x} ∧
      ∃ y, marks X τ ∩ holes D = {y} ∧ (D.card = 1 ↔ x = y) := by
  have hu : (false,x) ∈ X :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have ho : component π τ (false,x) ∈ openPaths X π τ :=
    Finset.mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨z,y,hz,hy,h1⟩ := ((open_components hπ hτ).2 _ hu).2 ho
  have hm : x ∈ marks X π ∩ holes (component π τ (false,x)) :=
    Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,self_mem_component⟩⟩
  rw [hz,Finset.mem_singleton] at hm
  subst z
  exact ⟨hz,y,hy,h1⟩

/-- Starting at the opposite mark with the matchings interchanged
recovers the original component. -/
lemma exists_opposite_mark (hπ : Valid X π) (hτ : Valid X τ)
    (hx : x ∈ marks X π) :
    ∃ y ∈ marks X τ,
      component τ π (false,y) = component π τ (false,x) := by
  obtain ⟨y,hy,_⟩ := (mark_path_endpoints hπ hτ hx).2
  have hm : y ∈ marks X τ ∩ holes (component π τ (false,x)) := by
    rw [hy]
    exact Finset.mem_singleton_self _
  obtain ⟨hn,hb⟩ := Finset.mem_inter.mp hm
  refine ⟨y,hn,?_⟩
  rw [component_swap τ π]
  exact component_eq_of_mem (Finset.mem_filter.mp hb).2

/-- Reindex the cost at the opposite ends of the paths. The bijection
from π-marks to the open components of the reversed pair preserves
the entire component, including its doublon count. -/
theorem sum_opposite_mark_cost (hπ : Valid X π) (hτ : Valid X τ)
    (g : A → ℝ) :
    (∑ x ∈ marks X π,
      (∑ y ∈ marks X τ ∩ holes (component π τ (false,x)), g y) *
        (doubles (component π τ (false,x))).card) =
      ∑ y ∈ marks X τ, g y * (doubles (component τ π (false,y))).card := by
  calc
    _ = ∑ D ∈ openPaths X τ π,
        (∑ y ∈ marks X τ ∩ holes D, g y) * (doubles D).card := by
      unfold openPaths
      refine Finset.sum_bij (fun x _ => component π τ (false,x))
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        obtain ⟨y,hy,he⟩ := exists_opposite_mark hπ hτ hx
        exact Finset.mem_image.mpr ⟨y,hy,he⟩
      · intro x hx z hz he
        exact mark_component_injOn hπ hτ hx hz he
      · intro D hD
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hD
        obtain ⟨x,hx,he⟩ := exists_opposite_mark hτ hπ hy
        exact ⟨x,hx,he⟩
    _ = _ := by
      rw [openPaths,Finset.sum_image (mark_component_injOn hτ hπ)]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [(mark_path_endpoints hτ hπ hy).1,Finset.sum_singleton]

/-! ## The deterministic variation estimate -/

/-- Summing the contribution of a fixed component over singleton
test sets counts each of its vertices once. -/
private lemma sum_singleton_hits {ι : Type} [DecidableEq ι]
    {D S : Finset ι} (hD : D ⊆ S) (r : ℝ) :
    (∑ u ∈ S, if Disjoint D {u} then 0 else r) =
      (D.card : ℝ) * r := by
  calc
    _ = ∑ u ∈ S, if u ∈ D then r else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ D <;> simp [Finset.disjoint_singleton_right,hu]
    _ = _ := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hD,Finset.sum_const,nsmul_eq_mul]

/-- A component of charge at most one has at most three vertices per
doublon unless it is a singleton. Equal endpoint values make the
singleton contribution vanish. -/
lemma component_weighted_sq_le {D : Config A} {a b : ℝ}
    (hd : (holes D).card ≤ (doubles D).card + 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (he : D.card = 1 → a = b) :
    (D.card : ℝ) * (a-b)^2 ≤
      3 * (a * (doubles D).card + b * (doubles D).card) := by
  by_cases h1 : D.card = 1
  · have hb0 := hb.1
    rw [he h1,sub_self]
    simp only [sq,mul_zero]
    positivity
  have hc := (card_split D).1
  have hk : D.card ≤ 3 * (doubles D).card := by omega
  have hk' : (D.card : ℝ) ≤ 3 * ((doubles D).card : ℝ) := by
    exact_mod_cast hk
  have hs : (a-b)^2 ≤ a+b := by
    nlinarith only [mul_le_of_le_one_right ha.1 ha.2,
      mul_le_of_le_one_right hb.1 hb.2,mul_nonneg ha.1 hb.1]
  calc
    _ ≤ 3 * ((doubles D).card : ℝ) * (a+b) :=
      mul_le_mul hk' hs (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- For two fixed valid matchings the total singleton variation is
bounded by three times the sum of the two oriented path costs. -/
theorem sum_variation_singleton_pair_le (hπ : Valid X π) (hτ : Valid X τ)
    (g : A → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∑ u ∈ X, ∑ x ∈ marks X π,
      if Disjoint (component π τ (false,x)) {u} then 0 else
        (g x - ∑ y ∈ marks X τ ∩ holes (component π τ (false,x)), g y)^2) ≤
      3 * ((∑ x ∈ marks X π, g x * (doubles (component π τ (false,x))).card) +
        ∑ y ∈ marks X τ, g y * (doubles (component τ π (false,y))).card) := by
  rw [Finset.sum_comm,← sum_opposite_mark_cost hπ hτ g,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hu : (false,x) ∈ X :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  rw [sum_singleton_hits (component_subset hπ hτ hu)]
  obtain ⟨y,hy,h1⟩ := (mark_path_endpoints hπ hτ hx).2
  rw [hy,Finset.sum_singleton]
  exact component_weighted_sq_le (component_holes_le hπ hτ hu)
    (hg x) (hg y) (fun he => congrArg g (h1.mp he))

/-! ## Averaging the two orientations -/

variable (W : Weights A)

lemma two_sum (X : Config A) {ι : Type} (I : Finset ι)
    (f : ι → Pairs A → Pairs A → ℝ) :
    (∑ i ∈ I, two W X (f i)) =
      two W X (fun π τ => ∑ i ∈ I, f i π τ) := by
  unfold two
  simp_rw [mean_sum]

/-- The two independent matching draws are exchangeable. This identity
holds algebraically for every choice of the weights. -/
lemma two_swap (X : Config A) (f : Pairs A → Pairs A → ℝ) :
    two W X (fun π τ => f τ π) = two W X f := by
  simp only [two,mean,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]
  refine congrArg (fun r : ℝ =>
    r / partition W X false / partition W X false) ?_
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun τ _ => ?_
  exact mul_left_comm _ _ _

lemma two_mul_add_swap (X : Config A) (r : ℝ)
    (f : Pairs A → Pairs A → ℝ) :
    two W X (fun π τ => r * (f π τ + f τ π)) =
      (2*r) * two W X f := by
  have hadd (p q : Pairs A → ℝ) :
      mean W X false (fun π => p π + q π) =
        mean W X false p + mean W X false q := by
    simp only [mean,mul_add,Finset.sum_add_distrib,add_div]
  calc
    _ = r * (two W X f + two W X (fun π τ => f τ π)) := by
      simp_rw [two,mean_mul,hadd]
    _ = _ := by
      rw [two_swap W X f]
      ring

/-- The total variation over singleton defect sets is bounded by six
times the weighted open-path cost. The factor three comes from the
component size estimate and the factor two from the two endpoints. -/
theorem sum_variation_singleton_le_pathCost
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {X : Config A} (ha : allowed X)
    (g : A → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∑ u ∈ X, variation W X {u} g) ≤ 6 * pathCost W X g := by
  unfold variation pathCost
  rw [two_sum W X X,show (6:ℝ) = 2 * 3 by norm_num,
    ← two_mul_add_swap W X 3]
  unfold two
  apply mean_mono_valid W hw hs ha false
  intro π hπ
  apply mean_mono_valid W hw hs ha false
  intro τ hτ
  exact sum_variation_singleton_pair_le hπ hτ g hg

/-- The weighted variation bound with the lower and upper bounds on
the profile given separately. -/
theorem weighted_variation
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {X : Config A} (ha : allowed X)
    (g : A → ℝ) (hg : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    (∑ u ∈ X, variation W X {u} g) ≤ 6 * pathCost W X g :=
  sum_variation_singleton_le_pathCost W hw hs ha g
    (fun x => ⟨hg x,hg1 x⟩)

end Match

end FromZero
