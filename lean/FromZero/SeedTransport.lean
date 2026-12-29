-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MovedGraph
public import FromZero.SeedPaths
public import FromZero.LocalMove
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-! ## Relabeling independent finite choices -/

section Relabel

variable {ι κ : Type} [DecidableEq κ] {e : ι → κ}

private lemma mem_relabel_image (he : Function.Injective e)
    (B : Finset ι) (x : ι) :
    e x ∈ B.image e ↔ x ∈ B := by
  constructor
  · intro hx
    obtain ⟨y, hy, h⟩ := Finset.mem_image.mp hx
    have hyx : y = x := he h
    exact hyx ▸ hy
  · exact fun hx => Finset.mem_image_of_mem e hx

/-- An injective relabeling gives a bijection between the subsets
of a finite set and the subsets of its image. -/
lemma sum_powerset_image {R : Type} [AddCommMonoid R]
    (he : Function.Injective e) (D : Finset ι) (F : Finset κ → R) :
    (∑ C ∈ (D.image e).powerset, F C) =
      ∑ B ∈ D.powerset, F (B.image e) := by
  symm
  refine Finset.sum_bij (fun B _ => B.image e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro B hB
    exact Finset.mem_powerset.mpr
      (Finset.image_subset_image (f := e) (Finset.mem_powerset.mp hB))
  · intro B _ C _ h
    ext x
    rw [← mem_relabel_image he B x, ← mem_relabel_image he C x, h]
  · intro C hC
    refine ⟨D.filter (fun x => e x ∈ C),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ :=
        Finset.mem_image.mp ((Finset.mem_powerset.mp hC) hy)
      exact Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨hx, hy⟩)

/-- Relabeling both the available and selected coordinates pulls
each Bernoulli parameter back along the same injection. -/
lemma bernoulli_image [DecidableEq ι] (he : Function.Injective e)
    (f : κ → ℝ) (D B : Finset ι) :
    bernoulli f (D.image e) (B.image e) =
      bernoulli (fun x => f (e x)) D B := by
  unfold bernoulli
  rw [Finset.prod_image he.injOn]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [mem_relabel_image he]

end Relabel

/-! ## Moving the initial seed configuration -/

variable {A : Type} [Fintype A] [DecidableEq A]

/- Moving the selected pairs and single marks moves their entire
seed configuration, with each endpoint retaining its species. -/
omit [Fintype A] in
lemma move_seedSet (u : Defect A) (z : A) (P : Pairs A) (H : Finset A) :
    seedSet (movePairs u z P) (H.image (moveSite u z false)) =
      (seedSet P H).image (move u z) := by
  have tag (b : Bool) (S : Finset A) :
      (S.image (moveSite u z b)).image (fun x => (b, x)) =
        (S.image (fun x => (b, x))).image (move u z) := by
    rw [Finset.image_image, Finset.image_image]
    rfl
  unfold seedSet
  rw [image_fst_movePairs, image_snd_movePairs, ← Finset.image_union,
    tag false, tag true, ← Finset.image_union]

/-- The independent initial seed average for a fixed pairing and
a fixed set of available single marks. -/
def pick (π : Pairs A) (M : Finset A) (p : A × A → ℝ) (m : A → ℝ)
    (g : Config A → ℝ) :=
  ∑ P ∈ π.powerset, ∑ H ∈ M.powerset,
    bernoulli p π P * bernoulli m M H * g (seedSet P H)

/-- The initial seed average in the definition of `startMean`. -/
lemma startMean_eq_mean_pick (W : Weights A) (X : Config A)
    (f : Pairs A → Config A → ℝ) :
    startMean W X f =
      mean W X false (fun π =>
        pick π (marks X π) (fun p => W.seed.pair p.1 p.2)
          W.seed.single (f π)) :=
  rfl

/-- Transport the initial seed average through a move. Reindexing
the pair and mark choices pulls back their respective seed rates.
The second move restores the original seed configuration. -/
theorem pick_move (u : Defect A) (z : A) (X : Config A) (π : Pairs A)
    (s : Seeds A) (g : Config A → ℝ) :
    pick (movePairs u z π) (marks (X.image (move u z)) (movePairs u z π))
      (fun p => s.pair p.1 p.2) s.single (fun T => g (T.image (move u z))) =
    pick π (marks X π) (fun p => s.pair (movePair u z p).1 (movePair u z p).2)
      (fun x => s.single (moveSite u z false x)) g := by
  rw [marks_move, movePairs_eq_image]
  unfold pick
  rw [sum_powerset_image (movePair_injective u z)]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [sum_powerset_image (moveSite_injective u z false)]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [bernoulli_image (movePair_injective u z),
    bernoulli_image (moveSite_injective u z false),
    ← movePairs_eq_image u z P, move_seedSet]
  simp only [image_move_involutive]

end FromZero.Match
