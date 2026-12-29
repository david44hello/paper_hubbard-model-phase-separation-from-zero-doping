-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedTransport
public import FromZero.RootBernoulli
public import FromZero.MixAffinity
public import FromZero.SeedRest
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X : Config A} {π : Pairs A}

def pickProb (X : Config A) (π : Pairs A) (p : A × A → ℝ) (m : A → ℝ) (T : Config A) :=
  pick π (marks X π) p m (fun S => ind (S = T))

lemma pickProb_nonneg (X : Config A) (π : Pairs A) {p : A × A → ℝ} {m : A → ℝ}
    (hp : ∀ v, p v ∈ Set.Icc (0:ℝ) (1/2)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) (1/2))
    (T : Config A) : 0 ≤ pickProb X π p m T := by
  refine Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun H _ =>
    mul_nonneg (mul_nonneg (bernoulli_nonneg hp _ _) (bernoulli_nonneg hm _ _)) ?_
  simp only [ind]
  split <;> simp

lemma pickProb_eq (X : Config A) (π : Pairs A) (p : A × A → ℝ) (m : A → ℝ) (T : Config A) :
    pickProb X π p m T =
      ∑ x ∈ π.powerset ×ˢ (marks X π).powerset,
        if seedSet x.1 x.2 = T then bernoulli p π x.1 * bernoulli m (marks X π) x.2 else 0 := by
  simp [pickProb,pick,Finset.sum_product,ind]

lemma affinity_nonneg_ber {ι : Type} [DecidableEq ι] (D : Finset ι)
    {p q : ι → ℝ} (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) (1/2))
    (hq : ∀ x, q x ∈ Set.Icc (0:ℝ) (1/2)) :
    0 ≤ berLoss D p q := by
  apply sub_nonneg.mpr
  refine (affinity_le_sqrt_sum_mul_sum D.powerset (bernoulli p D) (bernoulli q D)
    (fun _ _ => bernoulli_nonneg hp _ _) (fun _ _ => bernoulli_nonneg hq _ _)).trans ?_
  simp [bernoulli_sum]

theorem pick_loss (hπ : Valid X π) {p p' : A × A → ℝ} {m m' : A → ℝ}
    (hp : ∀ v, p v ∈ Set.Icc (0:ℝ) (1/2)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) (1/2))
    (hp' : ∀ v, p' v ∈ Set.Icc (0:ℝ) (1/2)) (hm' : ∀ x, m' x ∈ Set.Icc (0:ℝ) (1/2)) :
    affLoss X.powerset (pickProb X π p m) (pickProb X π p' m') ≤
      berLoss π p p' + berLoss (marks X π) m m' := by
  let H := marks X π
  let I := π.powerset ×ˢ H.powerset
  let a := fun x : Pairs A × Finset A => bernoulli p π x.1 * bernoulli m H x.2
  let b := fun x : Pairs A × Finset A => bernoulli p' π x.1 * bernoulli m' H x.2
  have he : affLoss I a b = 1 - (1-berLoss π p p')*(1-berLoss H m m') := by
    rw [affLoss,berLoss,berLoss,sub_sub_cancel,sub_sub_cancel,Finset.sum_product,Finset.sum_mul]
    apply congrArg (fun r : ℝ => 1-r)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold a b
    dsimp only
    rw [mul_mul_mul_comm,Real.sqrt_mul
      (mul_nonneg (bernoulli_nonneg hp _ _) (bernoulli_nonneg hp' _ _))]
  have ha : ∀ x ∈ I, 0 ≤ a x := fun x _ =>
    mul_nonneg (bernoulli_nonneg hp _ _) (bernoulli_nonneg hm _ _)
  have hb : ∀ x ∈ I, 0 ≤ b x := fun x _ =>
    mul_nonneg (bernoulli_nonneg hp' _ _) (bernoulli_nonneg hm' _ _)
  have h := affLoss_push I X.powerset a b (fun x => seedSet x.1 x.2) ha hb
    (fun x hx => Finset.mem_powerset.mpr (seedSet_subset hπ
      (Finset.mem_powerset.mp (Finset.mem_product.mp hx).1)
      (Finset.mem_powerset.mp (Finset.mem_product.mp hx).2)))
  rw [he] at h
  rw [show pickProb X π p m = _ from funext (pickProb_eq X π p m),
    show pickProb X π p' m' = _ from funext (pickProb_eq X π p' m')]
  refine h.trans ?_
  change 1 - (1-berLoss π p p')*(1-berLoss H m m') ≤ berLoss π p p' + berLoss H m m'
  linarith only [mul_nonneg (affinity_nonneg_ber π hp hp') (affinity_nonneg_ber H hm hm')]

end FromZero.Match
