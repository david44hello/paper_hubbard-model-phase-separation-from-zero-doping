-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProjection
public import FromZero.InsertionPrice
public import FromZero.AdditionMass
public import FromZero.LocalProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X : Config A} {R : Rule A} {K M : ℝ}

lemma step_penalty_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (X : Config A) (R : Rule A) (z : A) :
    0 ≤ stepMean W X R (stepPenalty W X R z) := by
  have hw₀ := fun x y => (hw x y).le
  rw [step_sum]
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (massAt_nonneg hw hs _ _ _) (massAt_nonneg hw hs _ _ _))
      (Finset.sum_nonneg fun u _ => ?_)
  exact add_nonneg (penalty_nonneg hw₀ _ _ _ _) (penalty_nonneg hw₀ _ _ _ _)

lemma step_penalty_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hm : ∀ Y π, Valid Y π → ∀ u, (∑ z, penalty W u z Y π) ≤ M)
    (X : Config A) (R : Rule A) :
    (∑ z, stepMean W X R (stepPenalty W X R z)) ≤
      (M+M) * stepMean W X R (fun _ _ T => T.card) := by
  simp_rw [step_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun π hπ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun τ hτ => ?_
  rw [← Finset.mul_sum,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (massAt_nonneg hw hs _ _ _) (massAt_nonneg hw hs _ _ _))
  unfold stepPenalty
  rw [Finset.sum_comm,mul_comm]
  refine le_trans (Finset.sum_le_sum (g := fun _ => M + M) ?_) ?_
  · intro u _
    rw [Finset.sum_add_distrib]
    exact add_le_add (hm _ _ (Finset.mem_filter.mp hπ).2 u)
      (hm _ _ (Finset.mem_filter.mp hτ).2 u)
  simp [nsmul_eq_mul,mul_add]

def StepInsertionBound (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (C : ℝ) (X : Config A) :=
  ∀ R : Rule A, R.valid X →
    (∑ B ∈ Finset.univ.filter (addition dist r X),
      stepMean W (X ∪ B) R (fun _ _ T => ind (¬Disjoint T B))) ≤
        C * stepMean W X R (fun _ _ T => T.card)

/-- The first inequality of Lemma 3.4, including the sum over all
admissible additions. Both tilts and both deleted sets are independent. -/
theorem step_insertion (d : Dim) :
    Uniform d fun _ _ W r _ C => StepInsertionBound W (distance (d := d)) r C := by
  intro r hr C₁ hC
  obtain ⟨K,hk,hl⟩ := local_law d r hr C₁ hC
  obtain ⟨M,hm,hp⟩ := summed_penalty d
  obtain ⟨D,hd,hsum⟩ := sum_additions_le d r
  refine ⟨D * ((K^2)^2 * (M+M)),by positivity,?_⟩
  intro L inst s κ hs X _ R hR
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  refine le_trans (hsum L X _
    (fun z => (K^2)^2 * stepMean W X R (stepPenalty W X R z))
    (fun z => mul_nonneg (sq_nonneg _) (step_penalty_nonneg hw hs.1 X R z))
    (fun B hb z hz => step_insertion_at hw hs.1 hk (hl L s κ hs) hb hz hR)) ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (step_penalty_total hw hs.1 (hp L s) X R) (sq_nonneg (K^2))) hd.le).trans_eq ?_
  simp only [W,mul_assoc]

end FromZero.Match
