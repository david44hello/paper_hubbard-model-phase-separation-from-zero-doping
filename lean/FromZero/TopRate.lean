-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TopNoise
public import FromZero.BudgetLimit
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
variable {A B F : ℝ}
variable {t : G.Record} {i : ℕ} {δ a : ℝ}
open ChainRate
variable {R k W : ℝ}

lemma levelLoss_nn (hu : 0 < U) (hK : 0 ≤ K) (G : Layout d L) (b c : ℝ) (i : ℕ) :
    0 ≤ levelLoss K G U b c i := by
  have hᵢ := unit_volume_pos G hu i
  unfold levelLoss
  positivity

lemma rate_order (hu : 0 < U) (hK : 0 ≤ K) (hR : K ≤ R)
    (_hw : 0 ≤ W) (hw' : W * K ≤ R) (G : Layout d L) (b c : ℝ) (i : ℕ) :
    W * levelLoss K G U b c i ≤ levelLoss R G U b c i := by
  have hᵢ := unit_volume_pos G hu i
  unfold levelLoss
  rw [← mul_assoc W,← mul_assoc W,← mul_assoc W]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hw' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR
      (Real.sqrt_nonneg _))) (Real.exp_pos _).le (hK.trans hR))
    (by positivity)) (sq_nonneg _)

lemma top_rate (hu : 0 < U) (hh : h ≤ torusSites d L)
    (hx : X.card = torusSites d L - h) (t : G.Record)
    (hK : 0 ≤ K) (hR : K ≤ R) (hw : 0 ≤ W) (hw' : W * (2 / rhoStarConst d) * K ≤ R)
    (b c : ℝ) :
    W * (levelLoss K G U b c G.k * G.scale U G.k ^ d.toNat *
      (charged G U t X G.k).card) ≤ levelLoss R G U b c G.k * h := by
  have hρ := Sec1.rhoStarConst_pos d
  have h₁ := charged_top_sector hu hh hx t
  have h₂ := rate_order hu hK hR (by positivity : 0 ≤ W * (2 / rhoStarConst d)) hw' G b c G.k
  have h₃ := levelLoss_nn hu hK G b c G.k
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hw h₃),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg h)]

lemma finite_discount (k : ℕ) :
    ∑ i : Fin (k+1), (1/2:ℝ)^((i:ℕ)+1) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (1/2:ℝ)^(i+1))]
  simp_rw [pow_succ,← Finset.sum_mul,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  have h : 0 ≤ (1/2:ℝ)^(k+1) := by positivity
  generalize (1/2:ℝ)^(k+1) = z at h ⊢
  norm_num
  linarith only [h]

lemma small_sum {f : ℕ → ℝ} {k : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hf : ∀ i ≤ k, f i ≤ x * (1/2:ℝ)^(i+1) + (if i = k then y else 0)) :
    ∑ i : Fin (k+1), f i ≤ x + y := by
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k+1))))
    (fun i _ => hf i (Nat.le_of_lt_succ i.isLt))
  refine ht.trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add (mul_le_of_le_one_right hx (finite_discount k)) ?_
  rw [Finset.sum_eq_single_of_mem (Fin.last k) (Finset.mem_univ _)]
  · simp
  exact fun i _ hi => ite_eq_right fun he => hi (Fin.ext he)

end FromZero.Record
