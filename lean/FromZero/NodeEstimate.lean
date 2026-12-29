-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BlockCost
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

lemma geom_pos (d : Dim) (hr : 3 ≤ r) (hm : 0 < M) (hc : 0 < C₀) :
    0 < geomConst d r M C₀ := by
  have hp : 0 < r := by omega
  have hρ := Sec1.rhoStarConst_pos d
  have ht := zero_lt_one.trans_le (totalCost_ge d hc)
  unfold geomConst geomRate gradientConstant
  positivity

lemma path_pos (d : Dim) (r : ℕ) (hm : 0 < M) (hk : 0 < K) (hc : 0 < C₀) (S : ℝ) :
    0 < pathConst d r M K C₀ S := by
  have hρ := Sec1.rhoStarConst_pos d
  have ht := zero_lt_one.trans_le (totalCost_ge d hc)
  unfold pathConst pathRate
  positivity

theorem node_estimate (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀)
    (hε : ε ∈ Set.Icc (0:ℝ) 1) (hz : Z.good U C₀ ε r)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hm : 0 < M) (hk : 0 < K)
    (hg : Prescribed G) (h : profileControl r M K G)
    (hready : ∀ j ≤ G.k, readyAt G r U b c M S j) :
    NodeBound Z G U ε b c (8 * geomConst d r M C₀) (8 * pathConst d r M K C₀ S) := by
  intro j hj x hx X ha β W g T ℓ
  have hu' : 0 < U := by linarith
  have hn := mainAngle_same G U b c j x
  have hr' := hready j hj
  have flat (hv : u G U X j x < 1/2 ∨ 4 < u G U X j x) : nodePrice Z U β X = 0 :=
    node_flat hu hr hc hε hz (mainAngle_flat hu' hb hg h hj hx ha hr' hv) hn
  refine ⟨fun hv => flat (.inl hv),?_⟩
  let P := responseWeight G U b c j x X
  let α := geomRate d M
  let γ := pathRate d M (responseBound d r M (S+1))
  let A := geomConst d r M C₀
  let B := pathConst d r M K C₀ S
  have hp : 0 ≤ P := response_nonneg G U b c j x X
  have hα : 0 ≤ α := by unfold α geomRate; positivity
  have hγ : 0 ≤ γ := by unfold γ pathRate; positivity
  change nodePrice Z U β X ≤ P * (8*A / G.scale U 0 ^ 2 * ℓ ^ d.toNat +
    8*B * polaronR d U ^ 2 * (blockPaths G j x X +
      ε * exchangeJ U * blockCountAt G j x X))
  by_cases hv : 4 < u G U X j x
  · rw [flat (Or.inr hv)]
    have h₀ : 0 < A := geom_pos d hr hm hc
    have h₁ : 0 < B := path_pos d r hm hk hc S
    have h₂ : 0 < ℓ := unit_volume_pos G hu' j
    obtain ⟨hJ,hN⟩ := paths_nn G j x X
    have ht := (epsilon_range hu hε).1
    exact mul_nonneg hp (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (add_nonneg hJ (mul_nonneg ht hN))))
  have ha' := base_nn ha r G j x hp hα hγ
  have he' := tail_nn ha r G j x hp hγ
  have hprice := node_from_sites hu hr hc hε hz ha' he'
    (mainAngle_sites hu' hg h hm hj hx ha hr') hn
  have ht := site_arithmetic hu hc hε hm hk h hj hx ha hr'.1 hr'.2.1 (le_of_not_gt hv) hp S
  refine (hprice.trans (mul_le_mul_of_nonneg_left ht (by norm_num))).trans_eq ?_
  unfold A B ℓ
  ring

end FromZero.Record
