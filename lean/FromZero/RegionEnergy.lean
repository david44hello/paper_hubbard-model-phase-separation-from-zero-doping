-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ExteriorTarget
public import ExactHubbard.ThreeRegions
public import ExactHubbard.TorusGrand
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


def background (d : Dim) (U : ℝ) := -rawE d U 0 / exchangeJ U

lemma background_scale (d : Dim) (hu : 0 < U) :
    background d U / polaronR d U ^ d.toNat = -(polaronR d U ^ 2 * rawE d U 0) := by
  rw [← Join.scaled_volume d hu,background]
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  field_simp

def termPrice (Z : Potential d L) (U : ℝ) (f : Ensemble d L) (S : SetOfSites d L) :=
  polaronR d U ^ 2 * (f.avg (Z.short S) + f.avg (Z.tail S))

def box (Z : Potential d L) (U μ : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :=
  (∑ x ∈ A, Join.atom f U (background d U) μ 0 x) +
  (∑ x ∈ A, ∑ y ∈ A, Join.link f U x y) +
    ∑ S ∈ A.powerset, termPrice Z U f S

def touches (Z : Potential d L) (U : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :=
  ∑ S, if Disjoint S A then 0 else termPrice Z U f S

def layerEnergy (Z : Potential d L) (U μ : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :=
  (∑ x ∈ A, Join.atom f U (background d U) μ 0 x) +
  Restore.incident f U A + touches Z U f A

lemma box_slope (Z : Potential d L) (U μ m : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :
    box Z U m f A = box Z U μ f A - (m-μ) * f.avg (chargeOp A) := by
  rw [box,box,Join.atom_sum,Join.atom_sum]
  ring

lemma box_same (hz : Z.good U C ε r) (h : Same A f g) (μ : ℝ) :
    box Z U μ f A = box Z U μ g A := by
  unfold box
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Join.atom,Join.atom,h _ (Finset.singleton_subset_iff.mpr hx) _ (double_local x),
      h _ (Finset.singleton_subset_iff.mpr hx) _ (empty_local x)]
  · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hs : ({x,y} : SetOfSites d L) ⊆ A :=
      Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    rw [Join.link,Join.link,h _ hs _ (Join.local_bond x y U)]
  refine Finset.sum_congr rfl fun S hs => ?_
  have hh (F : Family d L) (hf : Local F) : f.avg (F S) = g.avg (F S) :=
    h _ (Finset.mem_powerset.mp hs) _ (Leaf.local_of_commute (hf S).2.1 (hf S).2.2)
  rw [termPrice,termPrice,hh Z.short hz.1,hh Z.tail hz.2.2.2.1]

lemma box_total (hz : Z.good U C ε r) (hu : 0 < U) (hL : 3 ≤ L) (μ : ℝ)
    (f : Ensemble d L) :
    box Z U μ f Finset.univ = energy Z U μ f Finset.univ := by
  let z := Low.zeroInteraction d
  have he : Z.ham U = z.ham U L + total (Z.short + Z.tail) := by
    rw [Potential.ham,Interaction.ham,show z.term L = 0 from Low.zeroInteraction_term _ _]
    simp only [total,Pi.zero_apply,Finset.sum_const_zero]
    abel
  have h₀ := Join.energy_formula f z U (background d U) μ Finset.univ 0
  rw [Join.regional,region_total z U hL,avg_plus,avg_real] at h₀
  simp only [Join.internal,z,Low.zeroInteraction_term,Pi.zero_apply,avg_zero,
    mul_zero,zero_mul,Finset.sum_const_zero,sub_zero,add_zero] at h₀
  have hb : background d U * regionVol (d := d) U (L := L) Finset.univ =
      -(polaronR d U ^ 2 * rawE d U 0) * torusSites d L := by
    rw [regionVol,sites_card,mul_div_left_comm,background_scale d hu,mul_comm]
  rw [hb] at h₀
  rw [box,h₀,show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp,
    energy_total hz,tilted,he,avg_plus,avg_real,avg_plus]
  simp only [termPrice,total,avg_sum,Pi.add_apply,avg_plus,← Finset.mul_sum]
  unfold z
  have hr := HubbardSurface.polaronR_pos d hu
  field_simp
  ring

end FromZero.Patch
