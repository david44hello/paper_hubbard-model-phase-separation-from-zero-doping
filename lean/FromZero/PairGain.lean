-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NearPairs
public import FromZero.PointCap
public import FromZero.Gain
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

def selected (I : SetOfSites d L) (X : Occupation d L) :=
  mean (bare (d := d)) (defects (d := d) X) false fun π =>
    ∑ p ∈ π, (surfaceSeeds I (fun _ => 0)).pair p.1 p.2

lemma selected_nn (I : SetOfSites d L) (X : Occupation d L) : 0 ≤ selected I X := by
  refine bare_mean_nonnegative _ _ (fun π => Finset.sum_nonneg fun p _ => ?_)
  unfold surfaceSeeds
  dsimp only
  split
  · exact ((pairCut_bounded (d := d) (L := L) (separation_nn I p.1)).2 p.1 p.2).1
  exact le_rfl

lemma gain_joint (I : SetOfSites d L)
    (hs : (surfaceSeeds I (seed G U b c t)).bounded) (ha : allowed (defects (d := d) X)) :
    1/5 * selected I X + 1/5 * Jcost G U b c t X ≤
      stopped (law (d := d) (surfaceSeeds I (seed G U b c t))) (defects (d := d) X) := by
  let s := surfaceSeeds I (seed G U b c t)
  let D := defects (d := d) X
  have hw := kernel_w (d := d) s
  have hg := (gain_of_residual (law (d := d) s) hw hs ha (startMean_rest _ hw hs ha)).2.1
  change 1/5 * mean (law (d := d) s) D false (fun π => ∑ p ∈ π, s.pair p.1 p.2) +
    1/5 * pathCost (law (d := d) s) D s.single ≤ _ at hg
  rw [mean_law_false_eq_bare,cost_eq_bare] at hg
  exact hg

lemma avg_gain (I : SetOfSites d L)
    (hs : (surfaceSeeds I (seed G U b c t)).bounded)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    1/5 * avg (d := d) ψ (selected I) + 1/5 * avg (d := d) ψ (Jcost G U b c t) ≤
      stoppedMean (d := d) (surfaceSeeds I (seed G U b c t)) ψ := by
  rw [← avg_times,← avg_times,← avg_plus]
  exact avg_mono_on fun X hx =>
    gain_joint I hs (charge_allowed hh (by_contra fun h => hx (hψ X h))).1

lemma avg_constant (hn : ‖ψ‖ = 1) (a : ℝ) :
    avg (d := d) ψ (fun _ => a) = a := by
  rw [avg,← Finset.sum_mul,← PiLp.norm_sq_eq_of_L2,hn,one_pow,one_mul]

lemma diagonal_count (hs : s.bounded) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) :
    countMean (d := d) s ψ s.base ≤ ∑ z, s.base z := by
  refine le_trans ?_ (avg_constant hn (∑ z, s.base z)).le
  refine avg_mono_on fun X hx => ?_
  have ha : allowed (defects (d := d) X) :=
    (charge_allowed hh (by_contra fun h => hx (hψ X h))).1
  have hz := positive_law (d := d) hs ha false
  rw [count_eq_mean]
  refine le_trans ?_ (mean_const _ hz _).le
  refine mean_mono _ _ (fun π => (weight_pos _ (kernel_w s) hs _ _ π).le) hz ?_
  exact fun π => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun z _ _ => (hs.2 z z).1)

end FromZero.Leaf
