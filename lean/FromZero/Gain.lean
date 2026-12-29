-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedPaths
public import FromZero.SeedRest
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] (W : Weights A) {X : Config A}

def residualLaw (W : Weights A) (X : Config A) :=
  ∀ f : Config A → Pairs A → ℝ,
    startMean W X (fun π S => f S (π.filter fun p => (true,p.2) ∉ S)) =
      startMean W X (fun _ S => mean W (X \ S) true (f S))

lemma first_growth (h : residualLaw W X) :
    started W X (fun _ _ T => ((doubles T).card : ℝ)) =
    startMean W X (fun _ S =>
      future W X (fun T => ((doubles T).card : ℝ)) 1 (firstRule S)) := by
  let g (S : Config A) (π : Pairs A) := mean W X false fun τ =>
    ((doubles (grow S ∅ π τ)).card : ℝ)
  have he (S : Config A) :
      future W X (fun T => ((doubles T).card : ℝ)) 1 (firstRule S) =
        mean W (X \ S) true (g S) := by
    simp only [future,stepMean,firstRule,Finset.sdiff_empty,Rule.next,g,ite_true,Bool.false_eq_true,ite_false,add_self_div_two]
  simp_rw [he]
  exact h g

lemma path_stopping (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (h : residualLaw W X) :
    (1/4:ℝ) * pathCost W X W.seed.single ≤ stopped W X := by
  have hfirst := pathCost_le_started_doubles W hw hs ha
  rw [first_growth W h] at hfirst
  have hsum := stopped_summable W hw hs ha
  have hnonneg := startMean_doubles_nonneg W hw hs ha
  have hle := hsum.le_tsum 1 (fun j _ => mul_nonneg (by positivity)
    (hnonneg.trans (startMean_future_doubles_bounds W hw hs ha j).1))
  refine le_trans (mul_le_mul_of_nonneg_left hfirst (by norm_num : (0:ℝ) ≤ 1/4)) ?_
  unfold stopped
  convert hle using 2
  norm_num

lemma gain_of_residual (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (h : residualLaw W X) :
    GainBound W (1/5) X := by
  refine ⟨matchings_open_components X,?_,split_mark W X
    (fun π => (weight_pos W hw hs X false π).le) (partition_pos W hw hs ha false)⟩
  linarith only [pair_seed_gain W hw hs ha,path_stopping W hw hs ha h]

theorem gain_from_conditioning (h : ∀ d : Dim, ∀ L : ℕ, ∀ [NeZero L],
    ∀ s : Seeds (V d L), s.bounded → ∀ X : Config (V d L), allowed X →
      residualLaw (law (d := d) s) X) : corollary_4_2 := by
  intro d
  refine ⟨1/5,by norm_num,?_⟩
  intro L inst s hs X ha
  exact gain_of_residual _ (kernel_pos (n := d.toNat) (dist := distance (d := d))
    (fun _ _ => Real.sqrt_nonneg _)) hs ha (h d L s hs X ha)

/-- Corollary 4.2. The same coefficient 1/5 works for both seed terms
at every allowed configuration and all bounded seed rates. -/
theorem gain : corollary_4_2 := by
  refine gain_from_conditioning ?_
  intro d L inst s hs X ha
  exact startMean_rest (law (d := d) s)
    (kernel_pos (n := d.toNat) (dist := distance (d := d)) (fun _ _ => Real.sqrt_nonneg _)) hs ha

end FromZero.Match
