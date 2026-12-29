-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.AddRatio
public import FromZero.AddGrowth
public import FromZero.LossTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {B X S : Config A} {β : Pairs A} {R : Rule A} {C : ℝ}
    {dist : A → A → ℝ} {r : ℕ} {w v : Pairs A → ℝ}

lemma ratio_added_rest (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hc : 0 < C)
    (hl : ∀ Y, allowed Y → LocalBound W dist r C Y)
    (hb : addition dist r X B) (hβ : β ∈ matchings B)
    (hS : S ⊆ X) (ha : allowed (X \ S)) (t : Bool) :
    ∃ w, LocalRatio W ((X ∪ B) \ S) B t (max 1 C) w ∧
      ∀ f : Pairs A → ℝ, mean W (X \ S) t (fun π => f (β ∪ π)) =
        mean W ((X ∪ B) \ S) t (fun π => w π * f π) := by
  rw [remove_before_union (hb.1.mono_left hS)]
  have h := (((hl _ ha).2 B (addition_rest hb S)).2 t).2 β hβ
  obtain ⟨w,hw',he⟩ := add_ratio hw hs ha (hb.1.mono_left Finset.sdiff_subset)
    hb.2.2.1 (Finset.mem_filter.mp hβ).2 hc h.1
  exact ⟨w,⟨hw'.1,fun π hπ => ⟨(hw'.2.1 _ hπ).1,(hw'.2.1 _ hπ).2.trans
    (le_max_right _ _)⟩,hw'.2.2⟩,he⟩

theorem step_condition (hr : R.valid X) (hd : Disjoint X B) (hv : Valid B β)
    (hw : ∀ f : Pairs A → ℝ, mean W (X \ R.S) R.a (fun π => f (β ∪ π)) =
      mean W ((X ∪ B) \ R.S) R.a (fun π => w π * f π))
    (hv' : ∀ f : Pairs A → ℝ, mean W (X \ R.prior) R.b (fun π => f (β ∪ π)) =
      mean W ((X ∪ B) \ R.prior) R.b (fun π => v π * f π))
    (g : Config A → ℝ) :
    stepMean W X R (fun _ _ T => g T) =
      stepMean W (X ∪ B) R (fun π τ T => w π * (v τ * g T)) := by
  unfold stepMean
  have he (p : Pairs A) :
      mean W ((X ∪ B) \ R.prior) R.b
        (fun q => w p * (v q * g (grow R.S R.prior p q))) =
        w p * mean W (X \ R.prior) R.b
          (fun q => g (grow R.S R.prior p (β ∪ q))) := by
    rw [mean_pull,hv' (fun q => g (grow R.S R.prior p q))]
  simp_rw [he]
  rw [← hw (fun p => mean W (X \ R.prior) R.b (fun q => g (grow R.S R.prior p (β ∪ q))))]
  refine mean_congr_valid W _ _ fun π hπ => mean_congr_valid W _ _ fun τ hτ => ?_
  exact congrArg g (grow_with_extra hr hd hπ hτ hv).symm

theorem step_add_loss (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hc : 0 < C)
    (hl : ∀ Y, allowed Y → LocalBound W dist r C Y)
    (hb : addition dist r X B) (hr : R.valid X) :
    loss X id (stepProb W X R) (stepProb W (X ∪ B) R) ≤
      2*(max 1 C)^2 * twoStep W (X ∪ B) R (fun _ _ _ _ U => ind (¬Disjoint U B)) := by
  obtain ⟨β,hβ⟩ := exists_matching (X := B) hb.2.2.1.symm.le
  obtain ⟨w,hw₁,hf⟩ := ratio_added_rest hw hs hc hl hb hβ hr.2.1 hr.2.2.1 R.a
  obtain ⟨v,hw₂,hg⟩ := ratio_added_rest hw hs hc hl hb hβ (hr.1.trans hr.2.1) hr.2.2.2 R.b
  have hr' := rule_added hr hb.1 hb.2.2.1
  apply loss_of_add_bound hw hs hr hr' Finset.subset_union_left
  intro g h
  rw [step_condition hr hb.1 (Finset.mem_filter.mp hβ).2 hf hg g,← step_signal_add]
  apply step_tilt hw hs hr' hw₁ hw₂ _ _ (le_max_left _ _) g h
  · intro π ρ _ _ _ he
    contradiction
  intro π ρ _ _ _ he
  contradiction

end FromZero.Match
