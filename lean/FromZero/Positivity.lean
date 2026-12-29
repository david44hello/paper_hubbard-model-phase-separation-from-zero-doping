-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Homogeneity
public import FromZero.Partition
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L) {U : ℝ}

theorem bare_mean_nonnegative (X : Config (V d L)) (f : Pairs (V d L) → ℝ)
    (hf : ∀ π, 0 ≤ f π) : 0 ≤ mean (bare (d := d)) X false f := by
  have hw (π : Pairs (V d L)) : 0 ≤ weight (bare (d := d)) X false π := by
    refine (weight_pos _ ?_ ?_ _ _ _).le
    · exact kernel_pos (n := d.toNat) (dist := distance (d := d)) (fun _ _ => Real.sqrt_nonneg _)
    · simp [bare,law,Seeds.bounded]
  exact div_nonneg (Finset.sum_nonneg fun π _ => mul_nonneg (hw π) (hf π))
    (Finset.sum_nonneg fun π _ => hw π)

lemma n_nonnegative (X : Occupation d L) (i : ℕ) (x : V d L) : 0 ≤ n G X i x := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun z _ => sq_nonneg _
  · apply bare_mean_nonnegative (d := d)
    intro π
    unfold ind
    split <;> simp

lemma pay_nonnegative (hu : 0 < U) (s : G.Record) (X : Occupation d L)
    (A : SetOfSites d L) : 0 ≤ pay G U s X A := by
  have hr := HubbardSurface.polaronR_pos d hu
  have hp := Sec1.rhoStarConst_pos d
  have hb : 0 ≤ G.scale U 0 := div_nonneg (Nat.cast_nonneg _) hr.le
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun x _ =>
    add_nonneg zero_le_one ?_) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => ?_)) (by positivity)
  · exact div_nonneg (n_nonnegative G X 0 x) (by positivity)
  · unfold ind
    split <;> simp

lemma volume_nonnegative (hu : 0 < U) (s : G.Record) : 0 ≤ interiorVolume G U s := by
  have hb : 0 ≤ G.scale U 0 := div_nonneg (Nat.cast_nonneg _)
    (HubbardSurface.polaronR_pos d hu).le
  unfold interiorVolume
  positivity

lemma decay_nonnegative (A : SetOfSites d L) (p : ℕ) (x : V d L) : 0 ≤ decay G A p x := by
  unfold decay
  split <;> positivity

lemma seed_nonnegative (hu : 0 < U) (b c₅ : ℝ) (s : G.Record) (x : V d L) :
    0 ≤ seed G U b c₅ s x := by
  have hb (i : ℕ) : 0 ≤ G.scale U i := div_nonneg (Nat.cast_nonneg _)
    (HubbardSurface.polaronR_pos d hu).le
  refine add_nonneg (div_nonneg (decay_nonnegative G _ _ _) (pow_nonneg (hb 0) _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun y _ => ?_))
  split
  · exact le_rfl
  refine mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (hb _) _))
    (add_nonneg ?_ (sq_nonneg _))) (decay_nonnegative G _ _ _)
  unfold ind
  split <;> simp

lemma J_nonnegative (hu : 0 < U) (b c₅ : ℝ) (s : G.Record) (X : Occupation d L) :
    0 ≤ Jcost G U b c₅ s X := by
  apply bare_mean_nonnegative (d := d)
  intro π
  apply bare_mean_nonnegative (d := d)
  intro τ
  exact Finset.sum_nonneg fun x _ => mul_nonneg (seed_nonnegative G hu _ _ _ _) (Nat.cast_nonneg _)

lemma avg_nonnegative (ψ : Vec d L) {f : Occupation d L → ℝ} (hf : ∀ X, 0 ≤ f X) :
    0 ≤ avg (d := d) ψ f :=
  Finset.sum_nonneg fun X _ => mul_nonneg (sq_nonneg _) (hf X)

lemma avg_penalty (ψ : Vec d L) (b c₅ : ℝ) (s : G.Record) :
    avg (d := d) ψ (FromZero.penalty G U b c₅ s) =
      G.scale U 0 ^ (d.toNat-1) * avg (d := d) ψ (fun X => P G U s X) +
      polaronR d U ^ 2 * U * avg (d := d) ψ (Jcost G U b c₅ s) := by
  simp only [avg,FromZero.penalty,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end FromZero
