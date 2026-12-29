-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CleaningLaw
public import FromZero.WeightedVariation
public import FromZero.CountProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

def pathWeight (s : A → ℝ) (u : Defect A) (X : Config A) (π τ : Pairs A) :=
  ∑ x ∈ marks X π, s x * ind (u ∈ component π τ (false,x) ∧
    (component π τ (false,x)).card ≠ 1)

def activeSum (W : Weights A) (X B : Config A) :=
  ∑ u ∈ B, startActive W X u

def singles (s : A → ℝ) : Seeds A := ⟨s,fun _ _ => 0⟩

def singlesAt {d : Dim} {L : ℕ} [NeZero L] (s : V d L → ℝ) :=
  law (d := d) (singles s)

omit [Fintype A] [DecidableEq A] in
lemma singles_bounded {s : A → ℝ} (hs : ∀ x, s x ∈ Set.Icc (0:ℝ) (1/2)) :
    (singles s).bounded := ⟨hs,by simp [singles]⟩

end FromZero.Match
