-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerGeometry
public import FromZero.ExteriorTarget
public import ExactHubbard.ThreeRegions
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


open Labels Leaf
variable {G : Layout d L} {t : G.Record} {I : SetOfSites d L}

/-- At the displaced void an abrupt replacement suffices because
the strip charge there is already paid by the path and pair terms. -/
def filled (A : SetOfSites d L) (f : Ensemble d L) :=
  Join.run (fun _ => Real.pi/2) f A.toList

lemma filled_empty (f : Ensemble d L) (hx : x ∈ A) :
    (filled A f).avg (emptyOp x) = 0 := by
  rw [filled,Join.run_empty _ _ _ _ A.nodup_toList]
  simp [Join.factor,hx]

lemma filled_double (f : Ensemble d L) (hx : x ∈ A) :
    (filled A f).avg (doubleOp x) = 0 := by
  rw [filled,Join.run_double _ _ _ _ A.nodup_toList]
  simp [Join.factor,hx]

lemma filled_same (A : SetOfSites d L) (f : Ensemble d L) :
    Same Aᶜ (filled A f) f := by
  intro S hs Q hq
  exact Join.run_outside _ _ _ hq.outside fun z hz hz' =>
    Finset.mem_compl.mp (hs hz') (Finset.mem_toList.mp hz)

lemma filled_count (A : SetOfSites d L) (f : Ensemble d L) (x : V d L) :
    count (filled A f) x ≤ count f x := by
  by_cases hx : x ∈ A
  · rw [count,filled_empty f hx,filled_double f hx,add_zero]
    exact count_nn f _
  exact ((filled_same A f).count_eq (Finset.mem_compl.mpr hx)).le

lemma filled_doubles (A B : SetOfSites d L) (f : Ensemble d L) :
    (filled A f).avg (localDoublons B) ≤ f.avg (localDoublons B) := by
  rw [localDoublons,avg_sum,avg_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [filled_double f hx]
    exact Join.avg_double _ _
  exact (filled_same A f _ (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hx))
    _ (double_local x)).le

lemma void_gap (hi : NearDense G t r I) (hr : 10 ≤ r) (u : Draw d G.q) :
    Restore.Gap (d := d) I (voidSide G t u) := by
  refine ⟨Finset.disjoint_left.mpr fun x hx hy => ?_,fun x hx y hy hadj => ?_⟩
  · have h := dense_separation hi hr hx hy
    rw [Whitney.torusMaxDist_self] at h
    omega
  have := dense_separation hi hr hx hy
  have := adj_max hadj
  have := G.grid.positive
  omega

lemma gap_extended (hi : NearDense G t r I) (hr : 10 ≤ r) (hM : r+10 ≤ G.M)
    (u : Draw d G.q) :
    expandTwo (d := d) (I ∪ voidSide G t u)ᶜ ⊆ collar G t := by
  intro y hy
  obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp hy
  refine layer_collar hi hr hM hx ?_
  have hp := G.grid.positive
  rcases Finset.mem_insert.mp hy with rfl | h
  · rw [Whitney.torusMaxDist_self]
    omega
  rcases Finset.mem_union.mp h with h|h
  · exact (adj_max (d := d) (by simpa using h : (torusGraph d.toNat L).Adj x y)).trans (by omega)
  obtain ⟨z,hz,hy⟩ := Finset.mem_biUnion.mp h
  have h₁ := adj_max (d := d) (by simpa using hz : (torusGraph d.toNat L).Adj x z)
  have h₂ := adj_max (d := d) (by simpa using hy : (torusGraph d.toNat L).Adj z y)
  exact (Whitney.torusMaxDist_triangle x z y).trans (by omega)

end FromZero.Patch
