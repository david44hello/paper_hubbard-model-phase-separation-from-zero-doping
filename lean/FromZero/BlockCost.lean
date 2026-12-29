-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NodeFromSites
public import FromZero.AnglePrice
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {P α β : ℝ}

lemma base_nn (ha : allowed (defects (d := d) X)) (r : ℕ) (G : Layout d L)
    (j : ℕ) (x : V d L) (hp : 0 ≤ P) (hα : 0 ≤ α) (hβ : 0 ≤ β) (y : V d L) :
    0 ≤ baseAt r G j x X P α β y := by
  obtain ⟨h₁,h₂,_⟩ := block_nonnegative G j x ha r y
  exact mul_nonneg hp (add_nonneg (mul_nonneg hα h₁) (mul_nonneg hβ h₂))

lemma tail_nn (ha : allowed (defects (d := d) X)) (r : ℕ) (G : Layout d L)
    (j : ℕ) (x : V d L) (hp : 0 ≤ P) (hβ : 0 ≤ β) (y : V d L) :
    0 ≤ tailAt r G j x X P β y :=
  mul_nonneg hp (mul_nonneg hβ (block_nonnegative G j x ha r y).2.2)

lemma paths_nn (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L) :
    0 ≤ blockPaths G j x X ∧ 0 ≤ blockCountAt G j x X :=
  ⟨pathCost_nonnegative _ _ (bare_weight_nonnegative (d := d) _) _
    (profile_nonnegative G j x),count_nonnegative _ _ (bare_weight_nonnegative (d := d) _) _
    (profile_nonnegative G j x)⟩

lemma total_base (ha : allowed (defects (d := d) X)) (r : ℕ) (G : Layout d L)
    (j : ℕ) (x : V d L) (hp : 0 ≤ P) (α : ℝ) (hβ : 0 ≤ β) :
    (∑ y, baseAt r G j x X P α β y) ≤
      P * (α * (∑ y, gradAt r G j x X y) + β * (3 * (1/4 * blockPaths G j x X))) := by
  unfold baseAt
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pathAt_sum G j x ha) hβ)) hp

lemma total_tail (ha : allowed (defects (d := d) X)) (h : profileControl r M K G)
    (j : ℕ) (x : V d L) (hp : 0 ≤ P) (hβ : 0 ≤ β) :
    (∑ y, tailAt r G j x X P β y) ≤
      P * (β * (K * (blockPaths G j x X + blockCountAt G j x X))) := by
  unfold tailAt
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((h j x).2 X ha) hβ) hp

def geomConst (d : Dim) (r : ℕ) (M C₀ : ℝ) :=
  totalCost d C₀ * geomRate d M * gradientConstant r (rhoStarConst d)

def pathConst (d : Dim) (r : ℕ) (M K C₀ S : ℝ) :=
  pathRate d M (responseBound d r M (S+1)) * (totalCost d C₀ + K)

lemma epsilon_range (hu : 4 ≤ U) (hε : ε ∈ Set.Icc (0:ℝ) 1) :
    ε * exchangeJ U ∈ Set.Icc (0:ℝ) 1 := by
  have hu' : 0 < U := by linarith
  have hj : exchangeJ U ≤ 1 := (div_le_one hu').mpr hu
  exact ⟨mul_nonneg hε.1 (div_nonneg (by norm_num) hu'.le),
    (mul_le_of_le_one_right hε.1 hj).trans hε.2⟩

lemma site_arithmetic (hu : 4 ≤ U) (hc : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 < M) (hk : 0 < K) (h : profileControl r M K G)
    (hj : j ≤ G.k) (hx : x ∈ G.centers j) (ha : allowed (defects (d := d) X))
    (hs : 1 ≤ G.scale U 0) (hl : G.scale U 0 ≤ G.scale U j)
    (hv : u G U X j x ≤ 4) (hp : 0 ≤ P) (S : ℝ) :
    let a := baseAt r G j x X P (geomRate d M) (pathRate d M (responseBound d r M (S+1)))
    let e := tailAt r G j x X P (pathRate d M (responseBound d r M (S+1)))
    polaronR d U ^ 2 * (totalCost d C₀ * (∑ y, a y) + ε * exchangeJ U * (∑ y, e y)) ≤
      P * (geomConst d r M C₀ / G.scale U 0 ^ 2 * G.scale U j ^ d.toNat +
        pathConst d r M K C₀ S * polaronR d U ^ 2 *
          (blockPaths G j x X + ε * exchangeJ U * blockCountAt G j x X)) := by
  have hρ := Sec1.rhoStarConst_pos d
  have hu' : 0 < U := by linarith
  have hn : n G X j x ≤ 4 * rhoStarConst d * G.scale U j ^ d.toNat := by
    rw [mul_assoc]
    exact (div_le_iff₀ (width_pos G hu' j)).mp hv
  have h₁ := grad_sum_volume r hj hx hu' hs hl hρ
    (markProb (bare (d := d)) (defects (d := d) X)) hn
  have hβ : 0 ≤ pathRate d M (responseBound d r M (S+1)) := by unfold pathRate; positivity
  have hα : 0 ≤ geomRate d M := by unfold geomRate; positivity
  obtain ⟨hJ,hN⟩ := paths_nn G j x X
  exact block_arithmetic (d := d) hp hJ hN hα hβ hk.le (totalCost_ge d hc)
    (epsilon_range hu hε) h₁ (total_base ha r G j x hp _ hβ) (total_tail ha h j x hp hβ)

end FromZero.Record
