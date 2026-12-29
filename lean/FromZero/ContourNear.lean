-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourSetup
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}


theorem close_in_triple (hi : i ≤ G.k) (hx : x ∈ G.centers i)
    (hnear : close G t i x) :
    ∃ y ∈ G.triple i x, y ∈ N G t := by
  obtain ⟨y,hy,p,hp,z,hz,hd⟩ := hnear
  have hyc := ((in_cells G (s := t) fine y).mp hy).1
  rw [base_corners] at hyc
  have hL := level_dvd G hi
  have hq : G.q ∣ G.sideAt i := dvd_mul_left _ _
  let a := cornerOf (G.sideAt i) y
  have ha : a ∈ G.centers i := cornerOf_mem_corners y
  have hpa : p ∈ cube (G.sideAt i) a :=
    cube_sub_cube_cornerOf G.grid.positive hq hL hyc hp
  have hya : y ∈ G.baseSet i a := by
    rw [block_membership G hi ha,Finset.mem_filter]
    exact ⟨hyc,mem_cube_cornerOf (side_pos G i) y⟩
  have hax : torusMaxDist a x ≤ G.sideAt i := by
    simpa only [one_mul] using Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1)
      (side_pos G i) hL ha hx hpa hz (by omega)
  exact ⟨y,Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hax⟩,hya⟩,hy⟩

end FromZero.Contours
