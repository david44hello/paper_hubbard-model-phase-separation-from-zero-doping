-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ClosedPairs
public import FromZero.SeedMeasure
public import FromZero.SeedPaths
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-! ## Restriction of independent Bernoulli choices -/

section Bernoulli

variable {ι : Type} [DecidableEq ι]

/-- Split the product weight into the contributions of the discarded
and retained coordinates. -/
lemma bernoulli_split (f : ι → ℝ) {D D' : Finset ι} (hD : D' ⊆ D)
    (B : Finset ι) :
    bernoulli f D B =
      bernoulli f (D \ D') (B \ D') * bernoulli f D' (B ∩ D') := by
  unfold bernoulli
  rw [← Finset.prod_sdiff hD]
  congr 1
  · refine Finset.prod_congr rfl fun x hx => ?_
    simp [(Finset.mem_sdiff.mp hx).2]
  · refine Finset.prod_congr rfl fun x hx => ?_
    simp [hx]

/-- Restricting a random subset to `D'` gives the Bernoulli average
on `D'`. The discarded coordinates have total weight one, so the
identity holds for arbitrary real rates. -/
theorem bernoulli_restrict (f : ι → ℝ) {D D' : Finset ι} (hD : D' ⊆ D)
    (g : Finset ι → ℝ) :
    (∑ B ∈ D.powerset, bernoulli f D B * g (B ∩ D')) =
      ∑ C ∈ D'.powerset, bernoulli f D' C * g C := by
  calc
    _ = ∑ z ∈ (D \ D').powerset ×ˢ D'.powerset,
        bernoulli f (D \ D') z.1 * (bernoulli f D' z.2 * g z.2) := by
      refine Finset.sum_nbij'
        (fun B : Finset ι => (B \ D',B ∩ D'))
        (fun z : Finset ι × Finset ι => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
      · intro B hB
        have hb := Finset.mem_powerset.mp hB
        refine Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr ?_,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
        intro x hx
        obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hb hx,hn⟩
      · rintro ⟨R,C⟩ hz
        obtain ⟨hr,hc⟩ := Finset.mem_product.mp hz
        have hR : R ⊆ D \ D' := Finset.mem_powerset.mp hr
        have hC : C ⊆ D' := Finset.mem_powerset.mp hc
        exact Finset.mem_powerset.mpr
          (Finset.union_subset (hR.trans Finset.sdiff_subset) (hC.trans hD))
      · intro B _
        change (B \ D') ∪ (B ∩ D') = B
        rw [Finset.sdiff_union_inter]
      · rintro ⟨R,C⟩ hz
        obtain ⟨hr,hc⟩ := Finset.mem_product.mp hz
        have hR : R ⊆ D \ D' := Finset.mem_powerset.mp hr
        have hC : C ⊆ D' := Finset.mem_powerset.mp hc
        refine Prod.ext ?_ ?_
        · change (R ∪ C) \ D' = R
          ext x
          rw [Finset.mem_sdiff,Finset.mem_union]
          exact ⟨fun h => h.1.resolve_right (fun hx => h.2 (hC hx)),
            fun hx => ⟨Or.inl hx,(Finset.mem_sdiff.mp (hR hx)).2⟩⟩
        · change (R ∪ C) ∩ D' = C
          ext x
          rw [Finset.mem_inter,Finset.mem_union]
          exact ⟨fun h => h.1.resolve_left
            (fun hx => (Finset.mem_sdiff.mp (hR hx)).2 h.2),
            fun hx => ⟨Or.inr hx,hC hx⟩⟩
      · intro B _
        rw [bernoulli_split f hD B,mul_assoc]
    _ = (∑ R ∈ (D \ D').powerset, bernoulli f (D \ D') R) *
        (∑ C ∈ D'.powerset, bernoulli f D' C * g C) := by
      rw [Finset.sum_product,Finset.sum_mul_sum]
    _ = _ := by rw [bernoulli_sum,one_mul]

/-- A restricted average can use a different integrand provided it
agrees on every selection after filtering. -/
theorem bernoulli_filter_congr (f : ι → ℝ) (D : Finset ι)
    (q : ι → Prop) [DecidablePred q] {g k : Finset ι → ℝ}
    (h : ∀ B ⊆ D, g B = k (B.filter q)) :
    (∑ B ∈ D.powerset, bernoulli f D B * g B) =
      ∑ C ∈ (D.filter q).powerset, bernoulli f (D.filter q) C * k C := by
  refine Eq.trans ?_ (bernoulli_restrict f (Finset.filter_subset q D) k)
  refine Finset.sum_congr rfl fun B hB => ?_
  have hb := Finset.mem_powerset.mp hB
  have he : B.filter q = B ∩ D.filter q := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx,hb hx]
    · simp [hx]
  rw [h B hb,he]

end Bernoulli

/-! ## Seeds outside a closed set -/

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Restricting pairs by their hole coordinate retains precisely the
original marks whose holes lie outside `T`. -/
lemma marks_outerPart (X T : Config A) (π : Pairs A) :
    marks (X \ T) (outerPart T π) =
      (marks X π).filter fun x => (false,x) ∉ T := by
  ext x
  simp only [marks,holes,outerPart,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨hx,ht⟩,hn⟩
    refine ⟨⟨hx,?_⟩,ht⟩
    intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact hn (Finset.mem_image.mpr
      ⟨p,Finset.mem_filter.mpr ⟨hp,ht⟩,rfl⟩)
  · rintro ⟨⟨hx,hn⟩,ht⟩
    refine ⟨⟨hx,ht⟩,?_⟩
    intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact hn (Finset.mem_image.mpr
      ⟨p,(Finset.mem_filter.mp hp).1,rfl⟩)

/-- Closure ensures that deleting `T` removes both endpoints of
each deleted seed pair. The remaining seed configuration is recovered
from the restricted matching and its remaining single marks. -/
lemma seedSet_outside {X T : Config A} {π P : Pairs A} {H : Finset A}
    (hπ : Valid X π) (hc : ClosedOn T π)
    (hP : P ⊆ π) (hH : H ⊆ marks X π) :
    seedSet P H \ T =
      seedSet (outerPart T P) (H.filter fun x => (false,x) ∉ T) := by
  have hcP : ClosedOn T P := fun p hp => hc p (hP hp)
  have hv := valid_outer (valid_seedSet hπ hP H) hcP
  have he := seedSet_marks hv
  rw [marks_outerPart,marks_seedSet hP hH] at he
  exact he.symm

/-- The seed average outside a closed set of defects agrees with the
seed average of the matching restricted to the complement. Both
discarded families of independent choices integrate to one. -/
theorem seedAvg_outside (W : Weights A) {X T : Config A} {π : Pairs A}
    (hπ : Valid X π) (hc : ClosedOn T π) (f : Config A → ℝ) :
    seedAvg W X π (fun S => f (S \ T)) = seedAvg W (X \ T) (outerPart T π) f := by
  unfold seedAvg
  rw [marks_outerPart]
  unfold outerPart
  simp only [mul_assoc,← Finset.mul_sum]
  refine bernoulli_filter_congr (fun p : A × A => W.seed.pair p.1 p.2)
    π (fun p => (false,p.1) ∉ T) ?_
  intro P hP
  refine bernoulli_filter_congr W.seed.single (marks X π)
    (fun x => (false,x) ∉ T) ?_
  intro H hH
  exact congrArg f (seedSet_outside hπ hc hP hH)

end Match

end FromZero
