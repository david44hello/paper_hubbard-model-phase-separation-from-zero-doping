-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MaskedEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    {A : Op d L} {Q : SetOfSites d L} {q : Bool}

def changes (Q : SetOfSites d L) (q : Bool) (X Y : Occupation d L) :=
  adjacentOn (d := d) Q X Y ∧
    (q = true → ((doublons (d := d) X) ∩ Q).card = ((doublons (d := d) Y) ∩ Q).card)

def localLoss (s : Seeds (V d L)) (Q : SetOfSites d L) (q : Bool) (X Y : Occupation d L) :=
  if changes (d := d) Q q X Y then pairLoss (d := d) s X Y else 0

def rowLoss (s : Seeds (V d L)) (Q : SetOfSites d L) (q : Bool) (X : Occupation d L) :=
  ∑ Y, localLoss (d := d) s Q q X Y

lemma changes_swap (Q : SetOfSites d L) (q : Bool) (X Y : Occupation d L) :
    changes (d := d) Q q X Y ↔ changes (d := d) Q q Y X :=
  ⟨fun h => ⟨⟨fun x hx σ => (h.1.1 x hx σ).symm,h.1.2.symm⟩,fun hq => (h.2 hq).symm⟩,
   fun h => ⟨⟨fun x hx σ => (h.1.1 x hx σ).symm,h.1.2.symm⟩,fun hq => (h.2 hq).symm⟩⟩

lemma localLoss_symm (s : Seeds (V d L)) (Q : SetOfSites d L) (q : Bool) (X Y : Occupation d L) :
    localLoss (d := d) s Q q X Y = localLoss (d := d) s Q q Y X := by
  unfold localLoss
  rw [changes_swap Q q X Y,pairLoss_symm s X Y]

lemma entry_bound (hs : s.bounded) (ho : OutsideCommute Q A) (hc : Commute A (localElectrons Q))
    (hd : q = true → Commute A (localDoublons Q))
    (ψ : Vec d L) (X Y : Occupation d L) :
    -(pairLoss (d := d) s X Y *
      (star (ψ X) * (A (unitVec (d := d) Y) X * ψ Y)).re) ≤
      onorm (d := d) A / 2 * (‖ψ X‖^2 * localLoss (d := d) s Q q X Y +
        ‖ψ Y‖^2 * localLoss (d := d) s Q q Y X) := by
  rw [localLoss_symm s Q q Y X,← add_mul,localLoss]
  have hn := onorm_nonneg (d := d) A
  have hp := pairLoss_nonneg hs X Y
  by_cases he : A (unitVec (d := d) Y) X = 0
  · rw [he,zero_mul,mul_zero,Complex.zero_re,mul_zero,neg_zero]
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    split
    · exact hp
    exact le_rfl
  have hv : changes (d := d) Q q X Y :=
    ⟨entry_local ho hc he,fun hq => entry_double (hd hq) he⟩
  rw [ite_eq_left hv,← mul_neg]
  have hxy := (neg_le_abs _).trans (Complex.abs_re_le_norm
    (star (ψ X) * (A (unitVec (d := d) Y) X * ψ Y)))
  rw [norm_mul,norm_star,norm_mul] at hxy
  have hxy' := hxy.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (basis_entry_bound A X Y) (norm_nonneg (ψ Y))) (norm_nonneg (ψ X)))
  refine (mul_le_mul_of_nonneg_left hxy' hp).trans ?_
  linarith only [mul_nonneg (mul_nonneg hp hn) (sq_nonneg (‖ψ X‖ - ‖ψ Y‖))]

theorem masked_local (hs : s.bounded) (ho : OutsideCommute Q A)
    (hc : Commute A (localElectrons Q)) (hd : q = true → Commute A (localDoublons Q))
    (ψ : Vec d L) :
    (∑ S, expect A (masked (d := d) s ψ S)) - expect A ψ ≤
      onorm (d := d) A * avg (d := d) ψ (rowLoss (d := d) s Q q) := by
  unfold masked
  rw [weighted_loss (prob (d := d) s) (prob_nonneg hs),← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum (fun X _ => Finset.sum_le_sum
    (fun Y _ => entry_bound hs ho hc hd ψ X Y))).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun X Y => ‖ψ Y‖^2 * localLoss (d := d) s Q q Y X)]
  simp only [← Finset.mul_sum,avg,rowLoss]
  exact le_of_eq (by ring)

end FromZero.Clean
