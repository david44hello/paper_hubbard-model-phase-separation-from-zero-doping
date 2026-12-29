-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalAffine
public import FromZero.LocalEntries
public import FromZero.CleaningWeights
public import FromZero.NegativeSector
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    {A : Op d L}

lemma affLoss_self {ι : Type} (D : Finset ι) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i ∈ D, p i = 1) : affLoss D p p = 0 := by
  have he (i : ι) : Real.sqrt (p i * p i) = p i := by
    rw [← sq,Real.sqrt_sq (hp i)]
  simp only [affLoss,he,ht,sub_self]

lemma affLoss_nonneg {ι : Type} (D : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ht : ∑ i ∈ D, p i = 1) (hu : ∑ i ∈ D, q i = 1) :
    0 ≤ affLoss D p q := by
  apply sub_nonneg.mpr
  refine (affinity_le_sqrt_sum_mul_sum D p q (fun i _ => hp i) (fun i _ => hq i)).trans ?_
  simp [ht,hu]

theorem masked_diagonal (hs : s.bounded) (ψ : Vec d L)
    (f : Occupation d L → ℂ) (h : ∀ φ X, A φ X = f X * φ X) :
    ∑ S, expect A (masked (d := d) s ψ S) = expect A ψ := by
  apply sub_eq_zero.mp
  unfold masked
  rw [weighted_loss (prob (d := d) s) (prob_nonneg hs)]
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun Y _ => ?_
  by_cases he : X = Y
  · subst Y
    rw [affLoss_self _ (prob_nonneg hs X) (prob_one hs X),zero_mul]
  rw [h]
  simp [he]

lemma masked_D (hs : s.bounded) (ψ : Vec d L) :
    ∑ S, expect (D d L) (masked (d := d) s ψ S) = expect (D d L) ψ :=
  masked_diagonal hs ψ _ (D_apply (d := d))

lemma masked_charge (hs : s.bounded) (ψ : Vec d L) :
    ∑ S, expect (chargeOp (d := d) Finset.univ) (masked (d := d) s ψ S) =
      expect (chargeOp (d := d) Finset.univ) ψ :=
  masked_diagonal hs ψ _ (chargeOp_univ_apply (d := d))

def pairLoss (s : Seeds (V d L)) (X Y : Occupation d L) :=
  affLoss Finset.univ (prob (d := d) s X) (prob (d := d) s Y)

lemma pairLoss_nonneg (hs : s.bounded) (X Y : Occupation d L) :
    0 ≤ pairLoss (d := d) s X Y :=
  affLoss_nonneg _ (prob_nonneg hs X) (prob_nonneg hs Y) (prob_one hs X) (prob_one hs Y)

lemma pairLoss_symm (s : Seeds (V d L)) (X Y : Occupation d L) :
    pairLoss (d := d) s X Y = pairLoss (d := d) s Y X := by
  unfold pairLoss affLoss
  apply congrArg (fun r : ℝ => 1-r)
  exact Finset.sum_congr rfl fun _ _ => congrArg Real.sqrt (mul_comm _ _)

end FromZero.Clean
