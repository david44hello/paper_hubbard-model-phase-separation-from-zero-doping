-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Grid
public import FromZero.Support
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

theorem side_dvd {i j : ℕ} (hij : i ≤ j) : G.sideAt i ∣ G.sideAt j := by
  induction hij with
  | refl => exact dvd_refl _
  | step _ ih => exact ih.trans (Nat.mul_dvd_mul_right (G.nested _) G.q)

theorem level_dvd {i : ℕ} (hi : i ≤ G.k) : G.sideAt i ∣ L :=
  (side_dvd G hi).trans G.fits

lemma side_pos (i : ℕ) : 0 < G.sideAt i := Nat.mul_pos (G.positive _) G.grid.positive

lemma base_corners : G.centers 0 = corners d L G.q := by
  simp [Layout.centers,Layout.sideAt,G.base]

theorem block_size {i : ℕ} (hi : i ≤ G.k) (a : V d L) :
    (G.baseSet i a).card = G.mult i ^ d.toNat :=
  card_gridBox G.grid.positive (Nat.le_of_dvd (NeZero.pos _) (level_dvd G hi)) a

theorem block_membership {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    G.baseSet i a = (corners d L G.q).filter (fun x => x ∈ cube (G.sideAt i) a) := by
  have hd : G.q ∣ G.sideAt i := dvd_mul_left _ _
  have hqa : a ∈ corners d L G.q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun j => hd.trans ((Finset.mem_filter.mp ha).2 j)⟩
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    refine Finset.mem_filter.mpr ⟨gridBox_subset_corners G.grid.divides hqa hx,?_⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_⟩
    have he := mem_latBox_zero.mp hv j
    let n := (v j).toNat
    have hn : v j = n := (Int.toNat_of_nonneg he.1).symm
    have hu : n < G.mult i := by unfold n; omega
    simp only [stepBy, add_sub_cancel_left, hn, Int.cast_natCast]
    rw [← Nat.cast_mul,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by
      rw [mul_comm G.q]; exact Nat.mul_lt_mul_of_pos_right hu G.grid.positive)
  · rw [block_size G hi,card_subcorners hd (level_dvd G hi) ha]
    rw [Layout.sideAt, Nat.mul_div_cancel _ G.grid.positive]

lemma decompose_corners (f : V d L → ℝ) {i : ℕ} (hi : i ≤ G.k) :
    ∑ z ∈ corners d L G.q, f z =
      ∑ a ∈ G.centers i, ∑ z ∈ G.baseSet i a, f z := by
  let g := fun x : V d L => cornerOf (G.sideAt i) x
  have hg : ∀ x ∈ corners d L G.q, g x ∈ G.centers i :=
    fun x _ => cornerOf_mem_corners x
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  apply Finset.sum_congr rfl
  intro a ha
  rw [block_membership G hi ha]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  refine Finset.filter_congr fun x _ => ?_
  constructor
  · intro he
    rw [← he]
    exact mem_cube_cornerOf (side_pos G _) x
  · exact fun hx => (eq_cornerOf_of_mem_cube (level_dvd G hi) ha hx).symm

lemma decompose_children (f : V d L → ℝ) {i : ℕ} (hi : i+1 ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers (i+1)) :
    ∑ z ∈ G.baseSet (i+1) a, f z =
      ∑ y ∈ G.centers i ∩ cube (G.sideAt (i+1)) a, ∑ z ∈ G.baseSet i y, f z := by
  let g := fun x : V d L => cornerOf (G.sideAt i) x
  have hdi := side_dvd G (Nat.le_succ i)
  have hL := level_dvd G hi
  have hchild (y : V d L) (hy : y ∈ G.centers i) :=
    cube_sub_cube_cornerOf (side_pos G i) hdi hL hy
  have hg : ∀ x ∈ G.baseSet (i+1) a, g x ∈ G.centers i ∩ cube (G.sideAt (i+1)) a := by
    intro x hx
    rw [block_membership G hi ha] at hx
    have hgy : g x ∈ G.centers i := cornerOf_mem_corners x
    have hx' := hchild _ hgy (mem_cube_cornerOf (side_pos G i) x)
    have he := (eq_cornerOf_of_mem_cube hL ha (Finset.mem_filter.mp hx).2).trans
      (eq_cornerOf_of_mem_cube hL (cornerOf_mem_corners (g x)) hx').symm
    exact Finset.mem_inter.mpr ⟨hgy,by rw [he]; exact mem_cube_cornerOf (side_pos G _) _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  rw [block_membership G hi ha,block_membership G (Nat.le_of_succ_le hi) hy]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h,_⟩,rfl⟩
    exact ⟨h,mem_cube_cornerOf (side_pos G _) x⟩
  · rintro ⟨h,hx⟩
    exact ⟨⟨h,(cube_subset_cube_iff hdi hL ha hy).mpr hy' hx⟩,
      (eq_cornerOf_of_mem_cube (level_dvd G (Nat.le_of_succ_le hi)) hy hx).symm⟩

end FromZero
