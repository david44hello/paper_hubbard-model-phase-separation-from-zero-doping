-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TwoChanges
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A} {X B : Config A}
    {R : Rule A} {K : ℝ} {q : Bool} {w v : Pairs A → ℝ}

theorem step_tilt (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hr : R.valid X)
    (hw₁ : LocalRatio W (X \ R.S) B R.a K w)
    (hw₂ : LocalRatio W (X \ R.prior) B R.b K v)
    (hd₁ : detects (X \ R.S) B q w) (hd₂ : detects (X \ R.prior) B q v) (hk : 1 ≤ K)
    (g : Config A → ℝ) (hg : ∀ T, |g T| ≤ 1) :
    stepMean W X R (fun _ _ T => g T) -
      stepMean W X R (fun π τ T => w π * (v τ * g T)) ≤
    2*K^2 * twoStep W X R (fun π τ p r U => ind (signal B q π τ p r U)) := by
  have he := add_le_add (switch_first hw hs hr hw₁ hd₁ hk g hg)
    (switch_second hw hs hr hw₁ hw₂ hd₂ hk g hg)
  rw [← step_add,← mul_add,← step_add] at he
  rw [← step_sub]
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · apply congrArg (stepMean W X R)
    funext π τ T
    ring
  unfold twoStep
  rw [← step_factor,← step_factor]
  apply congrArg (stepMean W X R)
  funext π τ T
  change K^2 * (signalStep W X B R q false π τ T + signalStep W X B R q true π τ T) =
    2*K^2 * ((signalStep W X B R q true π τ T + signalStep W X B R q false π τ T)/2)
  ring

theorem step_signal_move (W : Weights A) (X : Config A) (R : Rule A) (u : Defect A) :
    twoStep W X R (fun π τ p r U => ind (signal {u} true π τ p r U)) = active W X R u := by
  unfold active
  apply congrArg (twoStep W X R)
  funext π τ p r U
  apply congrArg ind
  apply propext
  constructor
  · rintro ⟨v,hv,_,h⟩
    rw [Finset.mem_singleton] at hv
    subst v
    exact h rfl
  · intro h
    exact ⟨u,Finset.mem_singleton_self _,h.elim And.left And.left,fun _ => h⟩

theorem step_signal_add (W : Weights A) (X B : Config A) (R : Rule A) :
    twoStep W X R (fun π τ p r U => ind (signal B false π τ p r U)) =
      twoStep W X R (fun _ _ _ _ U => ind (¬Disjoint U B)) := by
  apply congrArg (twoStep W X R)
  funext π τ p r U
  apply congrArg ind
  apply propext
  rw [disjoint_comm]
  simp [signal,Finset.not_disjoint_iff]

end FromZero.Match
