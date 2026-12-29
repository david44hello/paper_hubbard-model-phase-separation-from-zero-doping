-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BandMass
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


open Whitney

lemma side_room (hu : 0 < U) (hg : standard G U)
    (hi : i+1 ≤ G.k) :
    2 * ((G.M+4)*G.q) ≤ G.sideAt (i+1) := by
  refine le_trans ?_ (Nat.le_of_dvd (side_pos G (i+1)) (side_dvd G (by omega : 1 ≤ i+1)))
  have h₁ := hg.2.2.2.2 (by omega)
  have hp := unit_volume_pos G hu 0
  rw [scale_by_mult G U 1] at h₁
  have h₂ := le_of_mul_le_mul_right h₁ hp
  have h₃ : 2*(G.M+4) ≤ G.mult 1 := by
    have hM : 0 ≤ (G.M:ℝ) := by positivity
    exact_mod_cast (show (2:ℝ)*((G.M:ℝ)+4) ≤ G.mult 1 by linarith)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h₃

lemma read_descent (hu : 0 < U) (hg : standard G U)
    (ht : t ∈ leaves G) (hx : x ∈ thick G (N G t) (G.M+4))
    (hi : i ≤ G.k) (hr : G.tag t i (cornerOf (G.sideAt i) x) ≠ .none) :
    G.tag t 0 x ≠ .none := by
  obtain ⟨hc,y,hy,hd⟩ := Finset.mem_filter.mp hx
  induction i with
  | zero =>
    have he := eq_cornerOf_of_mem_cube (level_dvd G hi) hc
      (self_mem_cube (side_pos G 0) x)
    rwa [← he] at hr
  | succ i ih =>
    let a := cornerOf (G.sideAt (i+1)) x
    have ha : a ∈ G.centers (i+1) := cornerOf_mem_corners x
    have hx' : x ∈ cube (G.sideAt (i+1)) a := mem_cube_cornerOf (side_pos G _) x
    have he : G.expanded t (i+1) a := by
      by_contra h
      exact (Finset.mem_filter.mp ht).2.2 _ _
        ⟨⟨hi,Nat.succ_pos _,ha,hr,h⟩,.inr
          ⟨y,hy,y,self_mem_cube G.grid.positive _,x,hx',by
            rw [Whitney.torusMaxDist_comm]
            exact (Nat.mul_le_mul_left 2 hd).trans (side_room hu hg hi)⟩⟩
    let z := cornerOf (G.sideAt i) x
    have hz : z ∈ G.centers i := cornerOf_mem_corners x
    have hsub := cube_sub_cube_cornerOf (side_pos G i) (side_dvd G (Nat.le_succ i))
      (level_dvd G hi) hz (mem_cube_cornerOf (side_pos G i) x)
    have heq := eq_cornerOf_of_mem_cube (level_dvd G hi) (cornerOf_mem_corners z) hsub
    refine ih (by omega) (children_read G ht hi ha he z hz ?_)
    unfold a
    rw [← heq]
    exact mem_cube_cornerOf (side_pos G _) z

theorem near_read (hu : 0 < U) (hg : standard G U)
    (ht : t ∈ leaves G) (hx : x ∈ thick G (N G t) (G.M+4)) :
    G.tag t 0 x ≠ .none :=
  read_descent hu hg ht hx le_rfl (top_read G ht (cornerOf_mem_corners x))

theorem fringe_read (hu : 0 < U) (hg : standard G U)
    (ht : t ∈ leaves G) (hx : x ∈ fringe G t) :
    G.tag t 0 x ≠ .none := by
  obtain ⟨hc,y,hy,hxy⟩ := Finset.mem_filter.mp (fringe_near hx)
  exact near_read hu hg ht (Finset.mem_filter.mpr
    ⟨hc,y,hy,hxy.trans (Nat.mul_le_mul_right _ (by omega))⟩)

end FromZero.Leaf
