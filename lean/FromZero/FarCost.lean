-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PairCut
public import FromZero.RealHoles
public import FromZero.PadEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {U t ε C μ : ℝ}
    {h : ℕ} {ψ : Vec d L} {Z : Potential d L}

def pairBaseline (d : Dim) (t : ℝ) := 1/2 * (1 / (1+t)) ^ (d.toNat+1)
def farMean (d : Dim) {L : ℕ} [NeZero L] (t : ℝ) (ψ : Vec d L) :=
  avg (d := d) ψ fun X => mean (bare (d := d)) (defects (d := d) X) false
    fun π => ((farPairs (d := d) t π).card : ℝ)

lemma far_vs_stopped (ht : 0 ≤ t) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    farMean d t ψ ≤ 2 * avg (d := d) ψ (fun X =>
      stopped (law (d := d) (pairCut d L t)) (defects (d := d) X)) := by
  rw [farMean,avg,avg,Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hX : X.card = torusSites d L - h
  · rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (bare_mean_farPairs_le_stopped (d := d) ht (charge_allowed hh hX).1) (sq_nonneg _)
  · simp [hψ X hX]

lemma pair_count_expect (ht : 0 ≤ t) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (ε J : ℝ) :
    let s := pairCut d L t
    avg (d := d) ψ (fun X => count (law (d := d) s) (defects (d := d) X)
      (fun x => ((0:ℝ)^2+ε*J)*s.single x + ε*J*s.base x)) =
      ε * J * pairBaseline d t * h := by
  let s := pairCut d L t
  let c := ε * J * pairBaseline d t
  have hs (x : V d L) : ((0:ℝ)^2+ε*J)*s.single x + ε*J*s.base x = c := by
    rw [show s.single x = 0 from rfl,mul_zero,zero_add,pairCut_base (d := d) ht]
    rfl
  have h1 : (∑ X, ‖ψ X‖^2) = 1 := by rw [← PiLp.norm_sq_eq_of_L2,hn,one_pow]
  change avg (d := d) ψ (fun X => count (law (d := d) s) (defects (d := d) X)
    (fun x => ((0:ℝ)^2+ε*J)*s.single x + ε*J*s.base x)) = c*h
  conv_rhs => rw [← one_mul (c*h),← h1,Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hX : X.card = torusSites d L - h
  · obtain ⟨ha,hc⟩ := charge_allowed (d := d) hh hX
    have hmass := torus_mass (d := d) (pairCut_bounded (d := d) (L := L) ht) ha
    rw [hc,Nat.cast_add,add_comm] at hmass
    have hz : ∑ x, markProb (law (d := d) s) (defects (d := d) X) x = (h:ℝ) :=
      add_left_cancel hmass
    simp only [count,hs,← Finset.mul_sum,hz]
  · simp [hψ X hX]

def defectExcess (Z : Potential d L) (U μ : ℝ) (ψ : Vec d L) :=
  expect (tilted Z U μ) ψ - groundEnergy (tilted Z U μ) ⊤

/-- The charge factor in the single-mark cost is exactly h. In particular
both seed penalties together cost at most twice the base contribution. -/
theorem far_cost (hu : 0 < U) (hc : 0 ≤ C) (he : ε ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hclean : cleaning Z U μ ε 0 C (pairCut d L t) ψ) :
    U / 4 * farMean d t ψ ≤ defectExcess Z U μ ψ +
      2 * C * ε * exchangeJ U * torusSites d L * pairBaseline d t := by
  have hJ : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hb : 0 ≤ pairBaseline d t := by unfold pairBaseline; positivity
  have hε := he.1
  have hm := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hh)
    (show 0 ≤ C * ε * exchangeJ U * pairBaseline d t by positivity)
  have hv := mul_le_mul_of_nonneg_left (far_vs_stopped ht hh hψ)
    (show 0 ≤ U/4 by positivity)
  have heq := pair_count_expect ht hh hψ hn ε (exchangeJ U)
  dsimp only [cleaning] at hclean
  dsimp only [avg] at heq
  rw [hn,one_pow,mul_one,mul_one,pairCut_base_sum ht,heq] at hclean
  unfold avg at hv
  unfold defectExcess
  unfold pairBaseline at *
  linarith only [hm,hv,hclean]

lemma baseline_small (ht : 0 ≤ t) :
    2 * pairBaseline d t ≤ 1 / (1+t) := by
  have hu : 1/(1+t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [pairBaseline,pow_succ,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hu)

theorem few_far (hu : 4 ≤ U) (hc : 0 ≤ C) (he : ε ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hclean : cleaning Z U μ ε 0 C (pairCut d L t) ψ)
    {δ : ℝ} (hd : defectExcess Z U μ ψ ≤ δ * torusSites d L) :
    U / 4 * farMean d t ψ ≤ (δ + C / (1+t)) * torusSites d L := by
  have hp : 0 < U := by linarith
  have hj : exchangeJ U ≤ 1 := (div_le_one hp).mpr hu
  have hs : C*ε*exchangeJ U ≤ C :=
    (mul_le_of_le_one_right (mul_nonneg hc he.1) hj).trans (mul_le_of_le_one_right hc he.2)
  have hb : 0 ≤ 2*pairBaseline d t := by unfold pairBaseline; positivity
  have h := mul_le_mul_of_nonneg_right (mul_le_mul hs (baseline_small (d := d) ht) hb hc)
    (Nat.cast_nonneg (α := ℝ) (torusSites d L))
  refine (far_cost hp hc he ht hh hψ hn hclean).trans ?_
  rw [div_eq_mul_one_div C]
  linarith only [hd,h]

end FromZero
