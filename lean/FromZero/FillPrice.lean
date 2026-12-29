-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FilledEnergy
public import FromZero.LayerCost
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


lemma other_side (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (hr : 3 ≤ r) (hL : 2 ≤ L) (A : SetOfSites d L) (f : Ensemble d L) (μ : ℝ) :
    energy Z U μ (filled A f) Aᶜ ≤ energy Z U μ f Aᶜ +
      2 * surfaceRate d C * regionVol (d := d) U (Leaf.strip A r) +
      8 * (d.toNat:ℝ) * polaronR d U ^ 2 * ∑ x ∈ Leaf.strip A (r+1), count f x := by
  have h := region_loss hz hu hc he hr hL (filled_same A f) μ
  rw [strip_compl,Finset.sum_add_distrib] at h
  have h₁ := loss_sum (filled A f) A r hu C
  have h₂ := loss_sum f A r hu C
  have h₃ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Leaf.strip A (r+1))
    fun x _ => filled_count A f x) (Nat.cast_nonneg (α := ℝ) d.toNat)
  have h₄ : (∑ x ∈ Leaf.strip A r, loss (filled A f) U C x) +
      (∑ x ∈ Leaf.strip A r, loss f U C x) ≤
      2 * surfaceRate d C * exchangeJ U * (Leaf.strip A r).card +
      8 * (d.toNat:ℝ) * ∑ x ∈ Leaf.strip A (r+1), count f x := by linarith only [h₁,h₂,h₃]
  rw [← strip_units hu]
  linarith only [h,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (polaronR d U))]

theorem fill_price (hz : Z.good U C ε r) (hu : 0 < U) (hc : 0 < C) (he : ε ≤ 1)
    (hr : 3 ≤ r) (hL : 3 ≤ L) {I : SetOfSites d L} (hg : Restore.Gap (d := d) I A)
    (f : Ensemble d L) (μ m : ℝ) :
    box Z U m (filled A f) I + layerEnergy Z U μ (filled A f) (I ∪ A)ᶜ ≤
      energy Z U μ f Aᶜ - (m-μ) * f.avg (chargeOp I) +
      4 * surfaceRate d C * regionVol (d := d) U (Leaf.strip A r) +
      defectFee U f (Leaf.strip A (r+1)) := by
  have h := split_energy Z U μ (filled A f) A
  rw [split_layer hz hu hL hg] at h
  have hs : I ⊆ Aᶜ := fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hg.disjoint hx)
  have hm : Same I (filled A f) f := fun _ h => filled_same A f _ (h.trans hs)
  have h₁ := filled_box hz hu hc he hr (by omega : 2 ≤ L) A f μ
  have h₂ := other_side hz hu hc he hr (by omega : 2 ≤ L) A f μ
  have h₃ : 0 ≤ surfaceRate d C * regionVol (d := d) U (Leaf.strip A r) :=
    mul_nonneg (surface_pos d hc).le
      (div_nonneg (Nat.cast_nonneg _) (pow_pos (HubbardSurface.polaronR_pos d hu) _).le)
  rw [box_same hz hm,box_slope Z U μ m,← box_same hz hm μ,defectFee]
  linarith only [h,h₁,h₂,h₃]

end FromZero.Patch
