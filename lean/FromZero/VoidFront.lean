-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GainChoice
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


lemma void_center (hx : x ∈ voids G t) : x ∈ G.centers 0 :=
  ((in_cells G (s := t) (· = .negative) _).mp hx).1

lemma void_next {y : V d L} (hx : x ∈ voids G t)
    (hy : y ∈ G.centers 0) (hy' : y ∉ voids G t) (hd : torusMaxDist x y ≤ G.q) :
    y ∈ contour G t := by
  rcases in_some_class G t hy with h|h|h|h
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨h,x,Finset.mem_union_right _ hx,by rwa [Whitney.torusMaxDist_comm]⟩)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  exact (hy' h).elim

theorem void_front {r : ℕ} {y : V d L}
    (hx : x ∈ voids G t) (hy : y ∈ G.centers 0) (hy' : y ∉ voids G t)
    (hd : torusMaxDist x y ≤ r*G.q) :
    ∃ z ∈ contour G t, torusMaxDist x z ≤ r*G.q := by
  induction r generalizing x with
  | zero =>
    have he := Whitney.torusMaxDist_eq_zero.mp (show torusMaxDist x y = 0 by simpa using hd)
    exact (hy' (he ▸ hx)).elim
  | succ r ih =>
    obtain ⟨z,hz,hxz,hzy⟩ := intermediate G (void_center hx) hy hd
    by_cases hv : z ∈ voids G t
    · obtain ⟨w,hw,hzw⟩ := ih hv hzy
      refine ⟨w,hw,(Whitney.torusMaxDist_triangle x z w).trans ?_⟩
      rw [Nat.succ_mul]
      omega
    exact ⟨z,void_next hx hz hv hxz,hxz.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

lemma void_within {r : ℕ} (hx : x ∈ voids G t) (hn : x ∉ thick G (contour G t) r)
    {y : V d L} (hy : y ∈ G.centers 0) (hd : torusMaxDist x y ≤ r*G.q) :
    y ∈ voids G t := by
  by_contra h
  exact hn (Finset.mem_filter.mpr ⟨void_center hx,void_front hx hy h hd⟩)

end FromZero.Leaf
