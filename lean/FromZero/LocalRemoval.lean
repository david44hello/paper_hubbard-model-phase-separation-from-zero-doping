-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.EntryLoss
public import FromZero.RemovalEnergy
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

def atSite (s : Seeds (V d L)) (X : Occupation d L) (x : V d L) :=
  ∑ S : SetOfSites d L, prob (d := d) s X S * ind (x ∈ S)

def hitCost (s : Seeds (V d L)) (Q : SetOfSites d L) (X : Occupation d L) :=
  ∑ x ∈ Q, atSite (d := d) s X x

lemma site_nonneg (hs : s.bounded) (X : Occupation d L) (x : V d L) :
    0 ≤ atSite (d := d) s X x :=
  Finset.sum_nonneg fun S _ => mul_nonneg (prob_nonneg hs _ S) (ind_nonnegative _)

lemma site_total (hs : s.bounded) {X : Occupation d L} (ha : allowed (defects (d := d) X)) :
    (∑ x, atSite (d := d) s X x) = stopped (law (d := d) s) (defects (d := d) X) := by
  rw [← removeProb_size (kernel_w s) hs ha]
  unfold atSite
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum,prob,ite_eq_left ha]
  congr 1
  rw [show (∑ x, ind (x ∈ S)) = ∑ _x ∈ S, (1 : ℝ) by
    rw [← Finset.sum_subset (Finset.subset_univ S) (f := fun x => ind (x ∈ S))
      (fun x _ hx => by simp [ind,hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [ind,hx]]
  simp

lemma local_change (hs : s.bounded) (ho : OutsideCommute Q A)
    (ψ : Vec d L) (S : SetOfSites d L) :
    expect A (trial (d := d) s ψ S) - expect A (masked (d := d) s ψ S) ≤
      2 * onorm (d := d) A * (‖masked (d := d) s ψ S‖^2 * ∑ x ∈ Q, ind (x ∈ S)) := by
  have hn := onorm_nonneg (d := d) A
  have h₀ (x : V d L) (_ : x ∈ Q) := ind_nonnegative (x ∈ S)
  by_cases hd : Disjoint S Q
  · rw [trial,remove_outside S _ (masked_supported hs ψ S) ho hd,sub_self]
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg h₀))
  have hm : 1 ≤ ∑ x ∈ Q, ind (x ∈ S) := by
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hd
    exact le_trans (by simp [ind,hx]) (Finset.single_le_sum h₀ hx')
  have ha (φ : Vec d L) : |expect A φ| ≤ onorm (d := d) A * ‖φ‖ ^ 2 :=
    (bilin_cost A φ φ).trans_eq (by ring)
  have h₁ := (abs_le.mp (ha (trial (d := d) s ψ S))).2
  rw [trial_mass hs] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hm)
    (mul_nonneg (by norm_num) hn))
  linarith only [h₁,(abs_le.mp (ha (masked (d := d) s ψ S))).1]

theorem hit_identity (hs : s.bounded) (ψ : Vec d L) (Q : SetOfSites d L) :
    (∑ S : SetOfSites d L, ‖masked (d := d) s ψ S‖^2 * ∑ x ∈ Q, ind (x ∈ S)) =
      avg (d := d) ψ (hitCost (d := d) s Q) := by
  simp only [PiLp.norm_sq_eq_of_L2,masked_point hs,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [hitCost,atSite,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun S _ => by ring

theorem shift_local (hs : s.bounded) (ho : OutsideCommute Q A)
    (hc : Commute A (localElectrons Q)) (hd : q = true → Commute A (localDoublons Q))
    (ψ : Vec d L) :
    shift (d := d) s ψ A ≤ onorm (d := d) A *
      avg (d := d) ψ (fun X => rowLoss (d := d) s Q q X + 2 * hitCost (d := d) s Q X) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun S _ => local_change hs ho ψ S)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hit_identity hs] at h
  have he : avg (d := d) ψ (fun X => rowLoss (d := d) s Q q X + 2 * hitCost (d := d) s Q X) =
      avg (d := d) ψ (rowLoss (d := d) s Q q) + 2 * avg (d := d) ψ (hitCost (d := d) s Q) := by
    simp only [avg,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,shift]
  linarith only [h,masked_local hs ho hc hd ψ]

end FromZero.Clean
