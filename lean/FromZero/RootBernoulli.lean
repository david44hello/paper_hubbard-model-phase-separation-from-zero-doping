-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedGain
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-! ## Squared Hellinger loss for independent Bernoulli choices -/

variable {ι : Type} [DecidableEq ι]

/-- The squared Hellinger loss between two Bernoulli product laws. -/
def berLoss (D : Finset ι) (f g : ι → ℝ) :=
  1 - ∑ P ∈ D.powerset, Real.sqrt (bernoulli f D P * bernoulli g D P)

private lemma ber_compl_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2)) :
    0 ≤ 1-a :=
  sub_nonneg.mpr (ha.2.trans (by norm_num))

/-- The affinity of two independent product laws factors into the
affinities of their individual coordinates. -/
theorem bernoulli_affinity (D : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) (1/2))
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) (1/2)) :
    (∑ P ∈ D.powerset, Real.sqrt (bernoulli f D P * bernoulli g D P)) =
      ∏ x ∈ D, (Real.sqrt (f x*g x) + Real.sqrt ((1-f x)*(1-g x))) := by
  have hprod (P : Finset ι) :
      Real.sqrt (bernoulli f D P * bernoulli g D P) =
        ∏ x ∈ D, if x ∈ P then Real.sqrt (f x*g x)
          else Real.sqrt ((1-f x)*(1-g x)) := by
    unfold bernoulli
    rw [← Finset.prod_mul_distrib]
    induction D using Finset.induction_on with
    | empty => simp
    | @insert x D hx ih =>
      rw [Finset.prod_insert hx,Finset.prod_insert hx]
      by_cases hp : x ∈ P
      · simp only [ite_eq_left hp]
        rw [Real.sqrt_mul (mul_nonneg (hf x).1 (hg x).1),ih]
      · simp only [ite_eq_right hp]
        rw [Real.sqrt_mul (mul_nonneg (ber_compl_nonneg (hf x))
          (ber_compl_nonneg (hg x))),ih]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun P hP => ?_
  have he : (D.filter fun x => x ∉ P) = D \ P := by
    ext x
    simp
  rw [hprod P,Finset.prod_ite,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hP),he]

/-- The two-point loss is half the sum of the squared differences
of the square roots of the two masses. -/
lemma bernoulli_loss_eq {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) :
    1 - (Real.sqrt (a*b) + Real.sqrt ((1-a)*(1-b))) =
      ((Real.sqrt a - Real.sqrt b)^2 +
        (Real.sqrt (1-a) - Real.sqrt (1-b))^2) / 2 := by
  have ha' := ber_compl_nonneg ha
  have hb' := ber_compl_nonneg hb
  rw [Real.sqrt_mul ha.1,Real.sqrt_mul ha',sub_sq,sub_sq,
    Real.sq_sqrt ha.1,Real.sq_sqrt hb.1,Real.sq_sqrt ha',Real.sq_sqrt hb']
  ring

private lemma bernoulli_affinity_mem {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) :
    Real.sqrt (a*b) + Real.sqrt ((1-a)*(1-b)) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  apply sub_nonneg.mp
  rw [bernoulli_loss_eq ha hb]
  positivity

private lemma one_sub_prod_le_sum_one_sub (D : Finset ι) (u : ι → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    1 - (∏ x ∈ D, u x) ≤ ∑ x ∈ D, (1-u x) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    rw [Finset.prod_insert hx,Finset.sum_insert hx]
    have hs : 0 ≤ ∑ y ∈ D, (1-u y) :=
      Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hu y).2
    calc
      _ = (1-u x) + u x * (1 - ∏ y ∈ D, u y) := by ring
      _ ≤ (1-u x) + u x * (∑ y ∈ D, (1-u y)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (hu x).1)
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left hs (hu x).2)

/-- The squared Hellinger loss of the product is bounded by the sum
of the individual two-point losses. -/
theorem berLoss_le (D : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) (1/2))
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) (1/2)) :
    berLoss D f g ≤ ∑ x ∈ D, (1 - (Real.sqrt (f x*g x) +
      Real.sqrt ((1-f x)*(1-g x)))) := by
  rw [berLoss,bernoulli_affinity D f g hf hg]
  exact one_sub_prod_le_sum_one_sub D
    (fun x => Real.sqrt (f x*g x) + Real.sqrt ((1-f x)*(1-g x)))
    (fun x => bernoulli_affinity_mem (hf x) (hg x))

/-! ## Individual mark and pair estimates for Lemma 3.3(c) -/

/-- Rationalizing a difference of square roots without division.
Any lower bound for the first mass can be used as the multiplier. -/
private lemma sq_sqrt_sub_sqrt_mul_le {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ≤ x) :
    (Real.sqrt x - Real.sqrt y)^2 * t ≤ (x-y)^2 := by
  have hs : t ≤ (Real.sqrt x + Real.sqrt y)^2 := by
    calc
      t ≤ x := ht
      _ = (Real.sqrt x)^2 := (Real.sq_sqrt hx).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg x)
        (le_add_of_nonneg_right (Real.sqrt_nonneg y)) 2
  calc
    _ ≤ (Real.sqrt x - Real.sqrt y)^2 * (Real.sqrt x + Real.sqrt y)^2 :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = ((Real.sqrt x)^2 - (Real.sqrt y)^2)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hx,Real.sq_sqrt hy]

/-- A relative change in a mark probability gives a quadratic
loss. The estimate includes vanishing mark probabilities. -/
theorem berLoss_mark {a b κ : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) (h : |a-b| ≤ κ*a) :
    1 - (Real.sqrt (a*b) + Real.sqrt ((1-a)*(1-b))) ≤ 2*κ^2*a := by
  rcases ha.1.eq_or_lt with ha0|ha0
  · subst a
    rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at h
    subst b
    simp
  have hsq : (a-b)^2 ≤ κ^2*a*a := by
    calc
      _ = |a-b|^2 := (sq_abs _).symm
      _ ≤ (κ*a)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by ring
  have hon : (Real.sqrt a - Real.sqrt b)^2 ≤ κ^2*a := by
    apply le_of_mul_le_mul_right _ ha0
    exact (sq_sqrt_sub_sqrt_mul_le ha.1 hb.1 le_rfl).trans hsq
  have hoff : (Real.sqrt (1-a) - Real.sqrt (1-b))^2 ≤ κ^2*a := by
    apply le_of_mul_le_mul_right _ ha0
    calc
      _ ≤ ((1-a)-(1-b))^2 :=
        sq_sqrt_sub_sqrt_mul_le (ber_compl_nonneg ha)
          (ber_compl_nonneg hb) (by linarith only [ha.2])
      _ = (a-b)^2 := by ring
      _ ≤ _ := hsq
  rw [bernoulli_loss_eq ha hb]
  linarith only [hon,hoff,mul_nonneg (sq_nonneg κ) ha.1]

/-- For a pair probability, a one-sided comparison suffices for
a linear bound on the loss. -/
theorem berLoss_pair {a b K : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) (h : b ≤ K*a) :
    1 - (Real.sqrt (a*b) + Real.sqrt ((1-a)*(1-b))) ≤ (1+K)*a := by
  have ha' := ber_compl_nonneg ha
  have hb' := ber_compl_nonneg hb
  have hp : (1-a)*(1-b) ≤ 1 :=
    (mul_le_of_le_one_right ha' (sub_le_self _ hb.1)).trans
      (sub_le_self _ ha.1)
  have hs : (1-a)*(1-b) ≤ Real.sqrt ((1-a)*(1-b)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_of_le_one_right (mul_nonneg ha' hb') hp
  calc
    _ ≤ 1 - (1-a)*(1-b) :=
      sub_le_sub_left (hs.trans (le_add_of_nonneg_left
        (Real.sqrt_nonneg (a*b)))) _
    _ = a+b-a*b := by ring
    _ ≤ a+b := sub_le_self _ (mul_nonneg ha.1 hb.1)
    _ ≤ a+K*a := add_le_add le_rfl h
    _ = _ := by ring

end Match

end FromZero
