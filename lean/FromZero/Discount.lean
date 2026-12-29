-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Matching
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

lemma card_split (X : Config A) :
    X.card ≤ (holes X).card + (doubles X).card ∧ (holes X).card ≤ X.card := by
  let f := fun x : A => (false,x)
  let g := fun x : A => (true,x)
  have h : X = (holes X).image f ∪ (doubles X).image g := by
    ext ⟨b,x⟩
    cases b <;> simp [holes,doubles,f,g]
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.snd he
  constructor
  · conv_lhs => rw [h]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  · have hsub : (holes X).image f ⊆ X := by
      intro a ha
      rw [h]
      exact Finset.mem_union_left _ ha
    simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card hsub

lemma summable_card {ι : Type} [Fintype ι] (f : ℕ → Finset ι) :
    Summable (fun j => (1/2:ℝ)^j * (f j).card) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (Fintype.card ι : ℝ)
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun j => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ (f j)))
      (by positivity)) h

/-- Discounting one step of growth suffices. Each newly reached hole is
charged to one of two copies of a doublon at the next time. -/
theorem discounted (S : ℕ → Config A)
    (hg : ∀ j, (holes (S (j+1))).card ≤ (holes (S j)).card + 2 * (doubles (S (j+1))).card) :
    (∑' j : ℕ, (1/2:ℝ)^j * (S j).card) ≤
      2 * (S 0).card + 5 * ∑' j : ℕ, (1/2:ℝ)^j * (doubles (S j)).card := by
  let H := fun j => (1/2:ℝ)^j * (holes (S j)).card
  let D := fun j => (1/2:ℝ)^j * (doubles (S j)).card
  have hh : Summable H := summable_card (fun j => holes (S j))
  have hd : Summable D := summable_card (fun j => doubles (S j))
  have hs := summable_card S
  have hstep (j : ℕ) : H (j+1) ≤ 1/2 * H j + 2 * D (j+1) := by
    have hi : ((holes (S (j+1))).card : ℝ) ≤
        (holes (S j)).card + 2 * ((doubles (S (j+1))).card : ℝ) := by exact_mod_cast hg j
    have he := mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ (1/2:ℝ)^(j+1))
    unfold H D
    rw [pow_succ] at he ⊢
    linarith only [he]
  have hh' : Summable (fun j => H (j+1)) := (summable_nat_add_iff 1).mpr hh
  have hd' : Summable (fun j => D (j+1)) := (summable_nat_add_iff 1).mpr hd
  have he := hh'.tsum_le_tsum hstep ((hh.mul_left (1/2)).add (hd'.mul_left 2))
  rw [Summable.tsum_add (hh.mul_left (1/2)) (hd'.mul_left 2),
    tsum_mul_left,tsum_mul_left] at he
  have h0 : H 0 ≤ (S 0).card := by simpa [H] using (card_split (S 0)).2
  have hd0 : 0 ≤ D 0 := by unfold D; positivity
  have hcount (j : ℕ) : (1/2:ℝ)^j * (S j).card ≤ H j + D j := by
    unfold H D
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (card_split (S j)).1) (by positivity)
  refine (hs.tsum_le_tsum hcount (hh.add hd)).trans ?_
  rw [hh.tsum_add hd]
  change _ ≤ _ + 5 * ∑' i, D i
  linarith only [hh.tsum_eq_zero_add,hd.tsum_eq_zero_add,h0,hd0,he]

end FromZero.Match
