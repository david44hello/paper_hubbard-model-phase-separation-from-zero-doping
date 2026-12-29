-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Alignment
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y : Config A} {W : Weights A} {R : Rule A}
    {f : Config A → Config A} {a b : Rule A → ℝ}

lemma next_add_const (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (F : Rule A → ℝ) (c : ℝ) :
    nextMean W X (fun S => F S + c) R = nextMean W X F R + c := by
  unfold nextMean
  conv_rhs => rhs; rw [← step_const hw hs hr c]
  rw [← step_add]
  apply congrArg (stepMean W X R)
  funext π τ T
  ring

lemma strip_remainder {x y : ℝ} (h : ∀ n : ℕ, x ≤ y + 2 * (1/2:ℝ)^n) : x ≤ y := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2:ℝ)
  have hu := ht.const_add y
  rw [mul_zero,add_zero] at hu
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hu (Eventually.of_forall h)

/-- Comparison over arbitrarily many steps. The common error contracts
by a factor of one half, leaving the original geometric discount. -/
theorem cover_induction (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hf : Aligns X Y f)
    (ha : ∀ S, S.valid X → 0 ≤ a S) (hb : ∀ S, S.valid Y → 0 ≤ b S)
    (hp : ∀ R, R.valid X → (mapped f R).valid Y →
      stepCharge W X Y f R + (1/2:ℝ)*nextMean W X a R ≤ a R ∧
      stepCharge W X Y f R + (1/2:ℝ)*nextMean W Y b (mapped f R) ≤ b (mapped f R)) :
    covers W X Y f a b := by
  have hh (n : ℕ) : covers W X Y f
      (fun R => a R + 2 * (1/2:ℝ)^n) (fun R => b R + 2 * (1/2:ℝ)^n) := by
    induction n with
    | zero =>
      intro R hr ht
      have hl := (remaining_unit hw hs hr).loss (remaining_unit hw hs ht)
      have h₀ : remainderCost W X Y R (mapped f R) ≤ 2 :=
        (add_le_add hl.2 (pow_le_pow_left₀ hl.1 hl.2 2)).trans (by norm_num)
      simp only [pow_zero,mul_one]
      exact ⟨h₀.trans (le_add_of_nonneg_left (ha _ hr)),h₀.trans (le_add_of_nonneg_left (hb _ ht))⟩
    | succ n ih =>
      intro R hr ht
      obtain ⟨h₁,h₂⟩ := cover_step hw hs hf
        (fun S hS => add_nonneg (ha _ hS) (by positivity))
        (fun S hS => add_nonneg (hb _ hS) (by positivity)) ih hr ht
      rw [next_add_const hw hs hr] at h₁
      rw [next_add_const hw hs ht] at h₂
      obtain ⟨h₃,h₄⟩ := hp R hr ht
      simp only [pow_succ]
      constructor
      · linarith only [h₁,h₃]
      linarith only [h₂,h₄]
  exact fun R hr ht => ⟨strip_remainder (fun n => (hh n R hr ht).1),
    strip_remainder (fun n => (hh n R hr ht).2)⟩

theorem cover_discount (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hf : Aligns X Y f)
    (ha : ∀ S, S.valid X → 0 ≤ a S) (hb : ∀ S, S.valid Y → 0 ≤ b S)
    (hp : ∀ R, R.valid X → (mapped f R).valid Y →
      stepCharge W X Y f R ≤ a R ∧ stepCharge W X Y f R ≤ b (mapped f R)) :
    covers W X Y f (discount W X a) (discount W Y b) := by
  refine cover_induction hw hs hf
    (fun _ hS => discount_nonnegative hw hs hS ha)
    (fun _ hS => discount_nonnegative hw hs hS hb) ?_
  intro R hr ht
  obtain ⟨h₁,h₂⟩ := hp R hr ht
  exact ⟨(add_le_add h₁ le_rfl).trans_eq (discount_equation hw hs hr a).symm,
    (add_le_add h₂ le_rfl).trans_eq (discount_equation hw hs ht b).symm⟩

def initialCost (W : Weights A) (X : Config A) (a : Rule A → ℝ) :=
  startMean W X (fun _ S => a (firstRule S))

theorem cover_initial (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hx : allowed X) (hy : allowed Y) (hf : Aligns X Y f)
    (ha : ∀ S, S.valid X → 0 ≤ a S) (hb : ∀ S, S.valid Y → 0 ≤ b S)
    (hc : covers W X Y f a b) :
    let d := affLoss Finset.univ (removeProb W X) (removeProb W Y)
    let h := loss X f (startProb W X) (startProb W Y)
    d ≤ 8*h + initialCost W X a ∧ d ≤ 8*h + initialCost W Y b := by
  have hl := matched_law (r := fun T => remaining W X (firstRule T))
    (s := fun T => remaining W Y (firstRule T))
    (first_unit hw hs hx) (first_unit hw hs hy) hf.2.1 hf.2.2
    (fun _ _ h => remaining_unit hw hs (startProb_first_valid hw hs hx h))
    (fun _ _ h => remaining_unit hw hs (startProb_first_valid hw hs hy h))
    (fun T => a (firstRule T)) (fun T => b (firstRule T))
    (fun _ _ h => ha _ (startProb_first_valid hw hs hx h))
    (fun _ _ h => hb _ (startProb_first_valid hw hs hy h))
    (by
      intro T _ he he'
      have hh := hc _ (startProb_first_valid hw hs hx he)
        (by rw [mapped_first hf]; exact startProb_first_valid hw hs hy he')
      rw [mapped_first hf] at hh
      exact hh)
  dsimp only
  rw [removeProb_eq hw hs hx,removeProb_eq hw hs hy,initialCost,initialCost,
    ← startProb_sum W X,← startProb_sum W Y]
  exact ⟨(lossCost_le _).trans hl.1,(lossCost_le _).trans hl.2⟩

end FromZero.Match
