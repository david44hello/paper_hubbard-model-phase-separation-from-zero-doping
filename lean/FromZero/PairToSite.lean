-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CleaningProof
public import FromZero.SeedReduction
public import FromZero.MoveDecomposition
public import FromZero.DiscountCover
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L r : ℕ} [NeZero L] {s : Seeds (V d L)}
    {X : Occupation d L} {κ K : ℝ} {f g : V d L → ℝ}

def pairBound (s : Seeds (V d L)) (X : Occupation d L) (r : ℕ) (f g : V d L → ℝ) :=
  ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
    ∀ Y, changes (d := d) Q q X Y →
      pairLoss (d := d) s X Y ≤ ∑ x ∈ Q, (f x + if q then 0 else g x)

lemma row_of_pair (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hb : pairBound (d := d) s X r f g)
    (Q : SetOfSites d L) (hQ : Perturbation.Supported (d := d) r Q) (q : Bool) :
    rowLoss (d := d) s Q q X ≤ (4:ℝ)^r * ∑ x ∈ Q, (f x + if q then 0 else g x) := by
  let S := Finset.univ.filter fun Y => adjacentOn (d := d) Q X Y
  let c := ∑ x ∈ Q, (f x + if q then 0 else g x)
  have hn : 0 ≤ c := Finset.sum_nonneg fun x _ =>
    add_nonneg (hf x) (by split; exact le_rfl; exact hg x)
  have hcard : (S.card : ℝ) ≤ 4^r := by
    exact_mod_cast (adjacent_card (d := d) Q X).trans
      (Nat.pow_le_pow_right (by decide : 0 < 4) hQ.1)
  calc
    _ = ∑ Y ∈ S, localLoss (d := d) s Q q X Y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun Y _ hY => ?_
      have hn' : ¬changes (d := d) Q q X Y :=
        fun h => hY (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩)
      exact ite_eq_right hn'
    _ ≤ ∑ _Y ∈ S, c := by
      refine Finset.sum_le_sum fun Y _ => ?_
      unfold localLoss
      split
      next h => exact hb Q hQ q Y h
      exact hn
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hn

lemma stopped_le_main (hs : s.bounded) (κ : ℝ) (X : Occupation d L) :
    stopped (law (d := d) s) (defects (d := d) X) ≤ mainError (d := d) s κ X :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (count_nonnegative _ _
    (fun π => (weight_pos _ (kernel_w s) hs _ false π).le) _ (fun x => (hs.1 x).1)))

theorem site_of_pair (hs : s.bounded) (ha : allowed (defects (d := d) X))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h₁ : ∑ x, f x ≤ K * mainError (d := d) s κ X)
    (h₂ : ∑ x, g x ≤ K * tailError (d := d) s X)
    (hb : pairBound (d := d) s X r f g) :
    siteBound (d := d) s κ (4^r*K+2) r X := by
  have ht : 0 ≤ tailError (d := d) s X := by
    have hn := initial_nonneg (d := d) hs ha
    have h₀ := (startMean_doubles_nonneg _ (kernel_w s) hs ha).trans
      (startMean_doubles_le_stopped _ (kernel_w s) hs ha)
    exact add_nonneg (add_nonneg h₀ hn.1) hn.2.2
  refine ⟨fun x => 4^r*f x + 2*atSite (d := d) s X x,fun x => 4^r*g x,
    fun x => add_nonneg (mul_nonneg (by positivity) (hf x))
      (mul_nonneg (by norm_num) (site_nonneg hs _ _)),
    fun x => mul_nonneg (by positivity) (hg x),?_,?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,site_total hs ha,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left (stopped_le_main hs κ X) (by norm_num))
  · rw [← Finset.mul_sum,add_mul,mul_assoc]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_nonneg (by norm_num) ht)
  intro Q hQ q
  refine (add_le_add (row_of_pair hf hg hb Q hQ q) le_rfl).trans_eq ?_
  rw [hitCost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases q <;> simp
  ring

end FromZero.Clean
