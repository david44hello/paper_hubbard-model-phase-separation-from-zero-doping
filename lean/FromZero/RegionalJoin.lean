-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CutSum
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

lemma split_energy (Z : Potential d L) (U μ : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :
    energy Z U μ f A + energy Z U μ f Aᶜ = energy Z U μ f Finset.univ :=
  Finset.sum_add_sum_compl A _

lemma strip_compl (A : SetOfSites d L) (r : ℕ) :
    Leaf.strip Aᶜ r = Leaf.strip A r := by
  rw [Leaf.strip,Leaf.strip,compl_compl,Finset.union_comm]

lemma joined_count {j : Ensemble d L} (hf : Same A j f) (hg : Same Aᶜ j g)
    (B : SetOfSites d L) :
    ∑ x ∈ B, count j x ≤ (∑ x ∈ B, count f x) + ∑ x ∈ B, count g x := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [hf.count_eq hx]
    exact le_add_of_nonneg_right (count_nn g x)
  rw [hg.count_eq (Finset.mem_compl.mpr hx)]
  exact le_add_of_nonneg_left (count_nn f x)

lemma region_join (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (hr : 3 ≤ r) (hL : 2 ≤ L) {j : Ensemble d L}
    (hf : Same A j f) (hg : Same Aᶜ j g) (μ : ℝ) :
    energy Z U μ j Finset.univ ≤ energy Z U μ f A + energy Z U μ g Aᶜ +
      polaronR d U ^ 2 * (4 * surfaceRate d C * exchangeJ U * (Leaf.strip A r).card +
      12 * (d.toNat:ℝ) * ((∑ x ∈ Leaf.strip A (r+1), count f x) +
        ∑ x ∈ Leaf.strip A (r+1), count g x)) := by
  have h₁ := region_loss hz hu hc he hr hL hf μ
  have h₂ := region_loss hz hu hc he hr hL hg μ
  rw [strip_compl] at h₂
  rw [← split_energy Z U μ j A]
  refine (add_le_add h₁ h₂).trans ?_
  rw [add_add_add_comm,← mul_add,Finset.sum_add_distrib,Finset.sum_add_distrib]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have h₃ := mul_le_mul_of_nonneg_left (joined_count hf hg (Leaf.strip A (r+1)))
    (Nat.cast_nonneg (α := ℝ) d.toNat)
  linarith only [h₃,loss_sum j A r hu C,loss_sum f A r hu C,loss_sum g A r hu C]

def defectFee (U : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :=
  12 * (d.toNat:ℝ) * polaronR d U ^ 2 * ∑ x ∈ A, count f x

omit [NeZero L] in
lemma strip_units (hu : 0 < U) (A : SetOfSites d L) :
    polaronR d U ^ 2 * exchangeJ U * A.card = regionVol (d := d) U A := by
  have hR := HubbardSurface.polaronR_pos d hu
  rw [Leaf.exchange_scale d hu,Real.rpow_neg hR.le,rpow_dim,regionVol,div_eq_inv_mul]

/-- Join the physical states across the cut. The surface error only
uses a strip of fixed lattice thickness. The defect error charges
the same strip enlarged by one lattice step. -/
theorem splice_price {η : ℝ} (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (hr : 3 ≤ r) (hL : 2 ≤ L) (hfloor : Floor Z U η)
    (A : SetOfSites d L) (f g : Ensemble d L) :
    -(η * volume d U L) ≤ energy Z U (mZero d U) f A + energy Z U (mZero d U) g Aᶜ +
      4 * surfaceRate d C * regionVol (d := d) U (Leaf.strip A r) +
      defectFee U f (Leaf.strip A (r+1)) + defectFee U g (Leaf.strip A (r+1)) := by
  obtain ⟨j,hf,hg⟩ := ExactHubbard.Leaf.splice_ensemble A f g
  refine ((hfloor j).trans (region_join hz hu hc he hr hL hf hg _)).trans_eq ?_
  rw [← strip_units hu]
  unfold defectFee
  ring

end FromZero.Patch
