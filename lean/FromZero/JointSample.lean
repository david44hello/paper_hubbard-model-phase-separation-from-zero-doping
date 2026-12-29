-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Conditioning
public import FromZero.FilledLaw
public import ExactHubbard.SpinTable
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf ExactHubbard.Coherent WeakExchange.Flex WeakExchange.Absorb
variable {n l : ℕ} {R : Recorded d L n} {gauge : TJConf (V d L) → ℝ}
    {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c τ : ℝ}
    {Z₁ : Region d L}

def original (ψ : Vec d L) (hn : ‖ψ‖ = 1) : Law (Occupation d L) where
  weight X := ‖ψ X‖^2
  nonnegative _ := sq_nonneg _
  total := by rw [← PiLp.norm_sq_eq_of_L2,hn,one_pow]

def vacanciesAfter (A : SetOfSites d L) (X : Occupation d L) := emptySites X \ A

variable {S : SpinTable d L}

def spinPost (S : SpinTable d L) (i : Fin S.n) := (S.row i).post

theorem original_matches (hn : ‖ψ‖ = 1)
    (hr : (filled A (pureState (d := d) ψ hn)).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) (hS : ∀ w, S.avg (fun e => e.post.mean w) =
      ∑ k, ∑ a, w (holes a) * ‖R.waves gauge k a‖^2) :
    Condition.Matches (original (d := d) ψ hn) (vacanciesAfter A) S.ν (spinPost S) :=
  fun w => (hS w).trans (pure_filled_law hn hr hg w)

variable {hn : ‖ψ‖ = 1}

lemma original_support (h : Condition.Matches (original (d := d) ψ hn)
    (vacanciesAfter A) S.ν (spinPost S)) (i : Fin S.n) {X : Occupation d L}
    (hx : 0 < (Condition.liftLaw h i).weight X) : ψ X ≠ 0 := by
  have hh : 0 < ‖ψ X‖^2 := Condition.lift_support h i hx
  exact fun he => by simp [he] at hh

lemma measured_mean (h : Condition.Matches (original (d := d) ψ hn)
    (vacanciesAfter A) S.ν (spinPost S)) (w : Occupation d L → ℝ) :
    S.ν.mean (fun i => (Condition.liftLaw h i).mean w) = avg (d := d) ψ w :=
  Condition.lift_average h w

lemma measured_cube (h : Condition.Matches (original (d := d) ψ hn)
    (vacanciesAfter A) S.ν (spinPost S)) (G : Layout d L) (U : ℝ) (a : V d L)
    (i : Fin S.n) (hi : 0 < S.ν.weight i) :
    cubeOcc (S.row i).raw G.grid (polaronR d U) a =
      (Condition.liftLaw h i).mean (fun X =>
        blockCount (G.grid.χ a) (vacanciesAfter A X) / (rhoStarConst d * G.scale U 0 ^ d.toNat)) := by
  rw [(S.row i).count,show G.scale U 0 = (G.q:ℝ) / polaronR d U by
    simp [Layout.scale,Layout.sideAt,G.base]]
  exact (Condition.lift_project h hi (fun Y => blockCount (G.grid.χ a) Y /
    (rhoStarConst d * ((G.q:ℝ) / polaronR d U)^d.toNat))).symm

end FromZero.Patch
