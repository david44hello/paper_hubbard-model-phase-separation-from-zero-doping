-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ShellMass
public import FromZero.SurfaceProof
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

/-- Moving the center of a ball to the corner of its containing block
enlarges the radius by at most one block side. -/
theorem centers_ball (hi : i ≤ G.k) (x : V d L) (r : ℕ) :
    ((G.centers i).filter fun a => torusMaxDist x a ≤ r * G.sideAt i).card ≤
      (2*r+3)^d.toNat := by
  let y := cornerOf (G.sideAt i) x
  have hs := side_pos G i
  have hL := level_dvd G hi
  have hy : y ∈ G.centers i := cornerOf_mem_corners x
  have hxy : torusMaxDist x y < G.sideAt i :=
    Whitney.torusMaxDist_lt_of_mem_cube hs (Nat.le_of_dvd (NeZero.pos L) hL)
      (mem_cube_cornerOf hs x) (self_mem_cube hs y)
  have hsub : ((G.centers i).filter fun a => torusMaxDist x a ≤ r * G.sideAt i) ⊆
      neighborhood d (G.sideAt i) (r+1) y := by
    intro a ha
    obtain ⟨ha,hxa⟩ := Finset.mem_filter.mp ha
    have hay : torusMaxDist a y ≤ (r+1) * G.sideAt i := by
      refine (Whitney.torusMaxDist_triangle a x y).trans ?_
      rw [Whitney.torusMaxDist_comm a x,add_mul,one_mul]
      exact Nat.add_le_add hxa hxy.le
    obtain ⟨k,hk,he⟩ := near_offset (r := r+1) hs hL ha hy hay
    exact Finset.mem_image.mpr ⟨k,Fintype.mem_piFinset.mpr
      (fun j => Finset.mem_Icc.mpr (hk j)),he.symm⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [show 2*r+3 = 2*(r+1)+1 by omega]
  exact neighborhood_card y

/-- Every site in a block profile's support lies within three block
sides of its corner, uniformly over all levels and layouts. -/
theorem support_ball (hi : i ≤ G.k) (hx : x ∈ G.centers i)
    {z : V d L} (hz : z ∈ G.support i x) :
    torusMaxDist z x ≤ 3*G.sideAt i := by
  have hn : G.χsq i x z ≠ 0 := (Finset.mem_filter.mp hz).2
  have hex : ∃ a ∈ G.baseSet i x, G.grid.χ a z ≠ 0 := by
    by_contra h
    apply hn
    rw [Layout.χsq]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hzero : G.grid.χ a z = 0 := by_contra fun hχ => h ⟨a,ha,hχ⟩
    simp [hzero]
  obtain ⟨a,ha,hχ⟩ := hex
  rw [block_membership G hi hx] at ha
  obtain ⟨ha,hax⟩ := Finset.mem_filter.mp ha
  obtain ⟨y,hy,hzy⟩ := G.grid.support a ha z hχ
  have hq : G.q ∣ G.sideAt i := dvd_mul_left _ _
  have hL := level_dvd G hi
  have hyx : y ∈ cube (G.sideAt i) x :=
    (cube_subset_cube_iff hq hL hx ha).mpr hax hy
  have hs := side_pos G i
  have hd := Whitney.torusMaxDist_lt_of_mem_cube hs
    (Nat.le_of_dvd (NeZero.pos L) hL) hyx (self_mem_cube hs x)
  have hle : G.q ≤ G.sideAt i := Nat.le_of_dvd hs hq
  refine (Whitney.torusMaxDist_triangle z y x).trans ?_
  omega

end FromZero.Contours
