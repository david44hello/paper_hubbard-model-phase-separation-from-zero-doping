-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Continuation
public import FromZero.OneSided
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A} {X : Config A} {R : Rule A}

def remaining (W : Weights A) (X : Config A) (R : Rule A) (S : Finset A) :=
  ∑ T : Config A, continuation W X R T * ind (doubles T = S)

def afterCoin (W : Weights A) (X : Config A) (R : Rule A) (T : Config A) (S : Finset A) :=
  (remaining W X (R.next T true) S + remaining W X (R.next T false) S)/2

def nextLaw (W : Weights A) (X : Config A) (R : Rule A) (S : Finset A) :=
  ∑ T ∈ X.powerset, stepProb W X R T * afterCoin W X R T S

lemma first_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X) :
    UnitLaw X.powerset (startProb W X) :=
  ⟨fun _ _ => startProb_nonneg hw hs ha _,startProb_total hw hs ha⟩

lemma step_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X) :
    UnitLaw X.powerset (stepProb W X R) :=
  ⟨fun _ _ => stepProb_nonneg hw hs hr _,stepProb_total hw hs hr⟩

lemma remaining_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X) :
    UnitLaw Finset.univ (remaining W X R) := by
  constructor
  · exact fun _ _ => Finset.sum_nonneg fun T _ =>
      mul_nonneg (continuation_nonneg hw hs hr T) (ind_nonnegative _)
  unfold remaining
  rw [Finset.sum_comm,← continuation_total hw hs hr]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp [ind]

lemma coin_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    {T : Config A} (ht : stepProb W X R T ≠ 0) :
    UnitLaw Finset.univ (afterCoin W X R T) :=
  (remaining_unit hw hs (stepProb_next_valid hw hs hr ht true)).half
    (remaining_unit hw hs (stepProb_next_valid hw hs hr ht false))

lemma UnitLaw.mix {ι γ : Type} {D : Finset ι} {E : Finset γ} {p : ι → ℝ}
    {f : ι → γ → ℝ} (h : UnitLaw D p)
    (hf : ∀ i ∈ D, p i ≠ 0 → UnitLaw E (f i)) :
    UnitLaw E (fun x => ∑ i ∈ D, p i * f i x) := by
  constructor
  · intro x hx
    refine Finset.sum_nonneg fun i hi => ?_
    by_cases hp : p i = 0
    · simp [hp]
    exact mul_nonneg (h.1 i hi) ((hf i hi hp).1 x hx)
  rw [Finset.sum_comm,← h.2]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hp : p i = 0
  · simp [hp]
  rw [← Finset.mul_sum,(hf i hi hp).2,mul_one]

lemma nextLaw_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X) :
    UnitLaw Finset.univ (nextLaw W X R) :=
  (step_unit hw hs hr).mix (fun _ _ ht => coin_unit hw hs hr ht)

theorem remaining_eq (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X) :
    remaining W X R = fun S => (ind (doubles R.S = S) + nextLaw W X R S)/2 := by
  funext S
  simp only [remaining,continuation_step hw hs hr,add_mul,Finset.sum_add_distrib]
  have h₁ : (∑ T : Config A, (1/2:ℝ) * ind (R.S = T) * ind (doubles T = S)) =
      1/2 * ind (doubles R.S = S) := by
    rw [Finset.sum_eq_single R.S]
    · simp [ind]
    · exact fun T _ h => by simp [ind,Ne.symm h]
    simp
  rw [h₁]
  simp_rw [← step_prob_sum hw hs hr]
  simp only [mul_assoc,← Finset.mul_sum]
  rw [show (ind (doubles R.S = S) + nextLaw W X R S)/2 =
    1/2 * ind (doubles R.S = S) + 1/2 * nextLaw W X R S by ring]
  congr 2
  unfold nextLaw
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [mul_assoc,div_mul_eq_mul_div,add_mul,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_add_distrib,afterCoin,remaining]

theorem removeProb_eq (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (ha : allowed X) :
    removeProb W X = fun S =>
      ∑ T ∈ X.powerset, startProb W X T * remaining W X (firstRule T) S := by
  funext S
  rw [removeProb]
  simp_rw [exit_initial hw hs ha,← startProb_sum W X]
  have h (T : Config A) (a : ℝ) : (if doubles T = S then a else 0) =
      a * ind (doubles T = S) := by by_cases h : doubles T = S <;> simp [h,ind]
  simp_rw [h,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [remaining,Finset.mul_sum]

end FromZero.Match
