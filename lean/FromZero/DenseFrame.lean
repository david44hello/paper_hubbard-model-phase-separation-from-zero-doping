-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CutCharge
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open WeakExchange.Absorb Whitney HubbardCoexistence.Phys
variable {I : SetOfSites d L} {r m : ℕ} {y : V d L}

/-- The two sides after displacing the surface remain within two
base widths of the corresponding original regions. -/
def NearDense (G : Layout d L) (t : G.Record) (r : ℕ) (I : SetOfSites d L) :=
  I ⊆ thicken d (2 * (G.q:ℝ)) (inside G t r) ∧
  Iᶜ ⊆ thicken d (2 * (G.q:ℝ)) (inside G t r)ᶜ

abbrev foot (G : Layout d L) (x : V d L) := cornerOf G.q x

lemma foot_center (G : Layout d L) (x : V d L) : foot G x ∈ G.centers 0 := by
  rw [base_corners]
  exact cornerOf_mem_corners x

lemma foot_mem (G : Layout d L) (x : V d L) : x ∈ cube G.q (foot G x) :=
  mem_cube_cornerOf G.grid.positive x

lemma foot_near (h : torusMaxDist x y ≤ m*G.q) :
    torusMaxDist (foot G x) (foot G y) ≤ m*G.q :=
  torusMaxDist_corners_le_of_mem_cube G.grid.positive G.grid.divides
    (cornerOf_mem_corners _) (cornerOf_mem_corners _) (foot_mem G x) (foot_mem G y) h

lemma in_inside (G : Layout d L) (t : G.Record) (r : ℕ) (x : V d L) :
    x ∈ inside G t r ↔ foot G x ∉ thick G (N G t) r := by
  rw [inside_eq,mem_outerRegion_iff G.grid.positive G.grid.divides,
    within_iff t r (foot_center G x)]

lemma outside_thick (hi : NearDense G t r I) (hx : x ∉ I) :
    foot G x ∈ thick G (N G t) (r+2) := by
  obtain ⟨_,z,hz,hxz⟩ := Finset.mem_filter.mp (hi.2 (Finset.mem_compl.mpr hx))
  have hd := foot_near (G := G) (m := 2) (x := x) (y := z) (by exact_mod_cast hxz)
  rw [Finset.mem_compl,in_inside,not_not] at hz
  obtain ⟨_,a,ha,hza⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨foot_center G x,a,ha,
    (Whitney.torusMaxDist_triangle _ (foot G z) _).trans ?_⟩
  rw [add_mul]
  omega

lemma inside_far (hi : NearDense G t r I) (hx : x ∈ I)
    (hd : torusMaxDist x y ≤ m*G.q) (hm : m+2 ≤ r) :
    foot G y ∈ F G t := by
  obtain ⟨_,z,hz,hxz⟩ := Finset.mem_filter.mp (hi.1 hx)
  rw [in_inside] at hz
  have hd' := foot_near (G := G) (m := 2) (x := x) (y := z) (by exact_mod_cast hxz)
  have hxy := foot_near (G := G) hd
  rw [Whitney.torusMaxDist_comm] at hd'
  refine Finset.mem_sdiff.mpr ⟨foot_center G y,fun hn =>
    hz (Finset.mem_filter.mpr ⟨foot_center G z,foot G y,hn,
      (Whitney.torusMaxDist_triangle _ (foot G x) _).trans ?_⟩)⟩
  refine le_trans ?_ (Nat.mul_le_mul_right G.q hm)
  rw [add_mul]
  omega

lemma full_in_collar (hf : foot G x ∈ F G t)
    (hn : foot G x ∈ thick G (N G t) m) (hm : m ≤ G.M+2) :
    x ∈ collar G t := by
  obtain ⟨hc,y,hy,hxy⟩ := Finset.mem_filter.mp hn
  obtain ⟨z,hz,hxz⟩ := near_border G hf hy m hxy
  have hsub : border G t ⊆ contour G t := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
    exact Finset.mem_union_right _ ha
  exact Finset.mem_biUnion.mpr ⟨foot G x,Finset.mem_filter.mpr
    ⟨hc,z,hsub hz,hxz.trans (Nat.mul_le_mul_right G.q hm)⟩,foot_mem G x⟩

lemma transition_collar (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M)
    (hx : x ∈ I) (hy : y ∉ I) (hadj : (torusGraph d.toNat L).Adj x y) :
    x ∈ collar G t ∧ y ∈ collar G t := by
  have hd : torusMaxDist x y ≤ 1*G.q := by
    have h₁ := (torusMaxDist_le_distance (d := d) x y).trans (distance_le_one_of_adj hadj)
    rw [one_mul]
    exact (show torusMaxDist x y ≤ 1 by exact_mod_cast h₁).trans G.grid.positive
  have hnear := outside_thick hi hy
  refine ⟨full_in_collar (m := r+3) (inside_far hi hx
    (m := 0) (by simp) (by omega)) ?_ (by omega),
    full_in_collar (inside_far hi hx hd (by omega)) hnear (by omega)⟩
  obtain ⟨_,a,ha,hya⟩ := Finset.mem_filter.mp hnear
  refine Finset.mem_filter.mpr ⟨foot_center G x,a,ha,
    (Whitney.torusMaxDist_triangle _ (foot G y) _).trans ?_⟩
  have hxy := foot_near (G := G) hd
  rw [add_mul] at hya ⊢
  omega

theorem dense_cut (hi : NearDense G t r I) (hr : 10 ≤ r) (hm : r+10 ≤ G.M) :
    cuts (collar G t) I := by
  intro u v huv
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · exact .inl (iff_of_true hu hv)
  · exact .inr (transition_collar hi hr hm hu hv huv)
  · exact .inr (transition_collar hi hr hm hv hu huv.symm).symm
  exact .inl (iff_of_false hu hv)

end FromZero.Leaf
