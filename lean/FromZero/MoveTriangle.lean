-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DiscountCover
public import FromZero.LossTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- The first map may miss outcomes of the middle law, and the last
family may have total mass less than one. Completing the square leaves
a nonnegative term on each unmatched outcome. -/
lemma affLoss_triangle_injOn {ι κ : Type} {D : Finset ι} {E : Finset κ}
    {p : ι → ℝ} {q r : κ → ℝ} {f : ι → κ}
    (hp : UnitLaw D p) (hq : UnitLaw E q)
    (hr : ∀ j ∈ E, 0 ≤ r j) (ht : ∑ j ∈ E, r j ≤ 1)
    (hmap : ∀ i ∈ D, f i ∈ E) (hinj : Set.InjOn f (↑D : Set ι)) :
    affLoss D p (fun i => r (f i)) ≤
      2 * affLoss D p (fun i => q (f i)) + 2 * affLoss E q r := by
  classical
  let g := fun j => (2 * Real.sqrt (q j) - Real.sqrt (r j))^2
  have h₁ : (∑ i ∈ D, (4 * Real.sqrt (p i * q (f i)) -
      2 * Real.sqrt (p i * r (f i)))) ≤
      ∑ i ∈ D, (p i + g (f i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    dsimp only [g]
    rw [Real.sqrt_mul (hp.1 i hi), Real.sqrt_mul (hp.1 i hi)]
    linarith only [Real.sq_sqrt (hp.1 i hi),
      sq_nonneg (Real.sqrt (p i) - (2 * Real.sqrt (q (f i)) - Real.sqrt (r (f i))))]
  have hsub : D.image f ⊆ E := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hmap i hi
  have h₂ : (∑ i ∈ D, g (f i)) ≤ ∑ j ∈ E, g j := by
    calc
      (∑ i ∈ D, g (f i)) = ∑ j ∈ D.image f, g j := by
        rw [Finset.sum_image hinj]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => sq_nonneg _)
  have he : (∑ j ∈ E, g j) =
      ∑ j ∈ E, (4 * q j + r j - 4 * Real.sqrt (q j * r j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only [g]
    rw [Real.sqrt_mul (hq.1 j hj)]
    linarith only [Real.sq_sqrt (hq.1 j hj),Real.sq_sqrt (hr j hj)]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,hp.2] at h₁
  rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,hq.2] at h₂
  unfold affLoss
  linarith only [h₁,h₂,ht]

variable {A : Type} [DecidableEq A] {X Y : Config A} {u : Defect A} {z : A}

private lemma unitLaw_moved {p : Config A → ℝ}
    (hp : UnitLaw (X.image (move u z)).powerset p) :
    UnitLaw X.powerset (fun S => p (S.image (move u z))) := by
  refine ⟨?_,(sum_moved X u z p).trans hp.2⟩
  intro S hS
  exact hp.1 _ (Finset.mem_powerset.mpr
    (Finset.image_subset_image (Finset.mem_powerset.mp hS)))

/-- Prepending a move preserves the middle law under pullback.
The final law contributes at most unit mass on the aligned image. -/
theorem prepend_move {p q r : Config A → ℝ} {f : Config A → Config A}
    (hp : UnitLaw X.powerset p)
    (hq : UnitLaw (X.image (move u z)).powerset q)
    (hr : UnitLaw Y.powerset r)
    (hf : Aligns (X.image (move u z)) Y f) :
    loss X (fun S => f (S.image (move u z))) p r ≤
      2 * loss X (fun S => S.image (move u z)) p q +
      2 * loss (X.image (move u z)) f q r := by
  have hq' := unitLaw_moved hq
  let r' := fun S : Config A => r (f (S.image (move u z)))
  have hr' : ∀ S ∈ X.powerset, 0 ≤ r' S := by
    intro S hS
    have hm : S.image (move u z) ∈ (X.image (move u z)).powerset :=
      Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hS))
    exact hr.1 _ (hf.2.1 _ hm)
  have ht : (∑ S ∈ X.powerset, r' S) ≤ 1 :=
    (sum_moved X u z (fun T => r (f T))).le.trans (hr.subsum hf.2.1 hf.2.2)
  unfold loss
  rw [← sum_moved X u z]
  exact affLoss_triangle_injOn (f := id) (r := r') hp hq' hr' ht
    (fun _ hS => hS) (by intro S _ T _ h; exact h)

/-- Appending a move uses the full middle powerset to bound the
nonnegative square on the image of the alignment. -/
theorem append_move {p q r : Config A → ℝ} {f : Config A → Config A}
    (hp : UnitLaw X.powerset p)
    (hq : UnitLaw Y.powerset q)
    (hr : UnitLaw (Y.image (move u z)).powerset r)
    (hf : Aligns X Y f) :
    loss X (fun S => (f S).image (move u z)) p r ≤
      2 * loss X f p q +
      2 * loss Y (fun S => S.image (move u z)) q r := by
  have hr' := unitLaw_moved hr
  exact affLoss_triangle_injOn (f := f) (r := fun T => r (T.image (move u z)))
    hp hq hr'.1 hr'.2.le hf.2.1 hf.2.2

end FromZero.Match
