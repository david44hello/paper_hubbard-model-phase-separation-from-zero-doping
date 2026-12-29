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

/-- Reversing an open path preserves the event that it contains the
specified defect and has more than one vertex. -/
private lemma sum_opposite_pathWeight {π τ : Pairs A}
    (hπ : Valid X π) (hτ : Valid X τ) (s : A → ℝ) (u : Defect A) :
    (∑ x ∈ marks X π,
      (∑ y ∈ marks X τ ∩ holes (component π τ (false,x)), s y) *
        ind (u ∈ component π τ (false,x) ∧
          (component π τ (false,x)).card ≠ 1)) =
      pathWeight s u X τ π := by
  unfold pathWeight
  calc
    _ = ∑ D ∈ openPaths X τ π,
        (∑ y ∈ marks X τ ∩ holes D, s y) *
          ind (u ∈ D ∧ D.card ≠ 1) := by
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

/-- A singleton component has equal endpoint values. On a longer path
the squared difference is bounded by the sum of the endpoint values. -/
private lemma singleton_path_sq_le {ι : Type} [DecidableEq ι]
    (D : Finset ι) (u : ι) {a b p q : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hp : a ≤ 4 * p) (hq : b ≤ 4 * q)
    (he : D.card = 1 → a = b) :
    (if Disjoint D {u} then 0 else (a-b)^2) ≤
      4 * (p * ind (u ∈ D ∧ D.card ≠ 1) +
        q * ind (u ∈ D ∧ D.card ≠ 1)) := by
  by_cases hu : u ∈ D
  · by_cases hd : D.card = 1
    · simp [ind,hd,he hd]
    have hsq : (a-b)^2 ≤ a+b := by
      nlinarith only [mul_le_of_le_one_right ha.1 ha.2,
        mul_le_of_le_one_right hb.1 hb.2,mul_nonneg ha.1 hb.1]
    simpa [Finset.disjoint_singleton_right,ind,hu,hd,mul_add] using
      hsq.trans (add_le_add hp hq)
  · simp [Finset.disjoint_singleton_right,ind,hu]

/-- The variation at one defect is controlled by the seed weight of
the nontrivial open path through it. Exchangeability gives the same
expected contribution from each endpoint. -/
theorem variation_le_pathWeight (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X)
    (g : A → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ x, g x ≤ 4 * W.seed.single x) (u : Defect A) :
    variation W X {u} g ≤ 8 * two W X (pathWeight W.seed.single u X) := by
  unfold variation
  rw [show (8:ℝ) = 2 * 4 by norm_num,
    ← two_mul_add_swap W X 4 (pathWeight W.seed.single u X)]
  refine two_mono_valid hw hs ha fun π hπ τ hτ => ?_
  rw [← sum_opposite_pathWeight hπ hτ W.seed.single u,pathWeight,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨y,hy,h1⟩ := (mark_path_endpoints hπ hτ hx).2
  simp only [hy,Finset.sum_singleton]
  exact singleton_path_sq_le (component π τ (false,x)) u
    (hg x) (hg y) (hp x) (hp y) (fun h => congrArg g (h1.mp h))

/-- Every component meeting the test set contributes its squared
difference to at least one of the singleton terms. -/
private lemma hit_sq_le_sum_singletons {ι : Type} [DecidableEq ι]
    (D B : Finset ι) (t : ℝ) :
    (if Disjoint D B then 0 else t^2) ≤
      ∑ u ∈ B, if Disjoint D {u} then 0 else t^2 := by
  have hn (u : ι) (_ : u ∈ B) :
      0 ≤ (if Disjoint D {u} then 0 else t^2) := by
    split
    · exact le_rfl
    · exact sq_nonneg _
  by_cases hd : Disjoint D B
  · rw [ite_eq_left hd]
    exact Finset.sum_nonneg hn
  obtain ⟨u,hu,hb⟩ := Finset.not_disjoint_iff.mp hd
  refine le_trans ?_ (Finset.single_le_sum hn hb)
  simp [hd,Finset.disjoint_singleton_right,hu]

/-- The union bound for variation holds for every real profile and
every finite test set of defects. -/
theorem variation_le_singletons (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) (g : A → ℝ) (B : Config A) :
    variation W X B g ≤ ∑ u ∈ B, variation W X {u} g := by
  unfold variation
  rw [two_sum W X B]
  refine two_mono_valid hw hs ha fun π _ τ _ => ?_
  rw [Finset.sum_comm (s := B) (t := marks X π)]
  refine Finset.sum_le_sum fun x _ => ?_
  exact hit_sq_le_sum_singletons (component π τ (false,x)) B
    (g x - ∑ y ∈ marks X τ ∩ holes (component π τ (false,x)), g y)

end FromZero.Match
