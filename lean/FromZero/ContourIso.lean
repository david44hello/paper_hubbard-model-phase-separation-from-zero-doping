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


/-- Give full, mixed and few cubes the three colors used in
the finite grid isoperimetric inequality. -/
def colorOf (t : G.Record) (x : V d L) : Kind :=
  if x ∈ F G t then .full else if x ∈ mixed G t then .low else .void

lemma colors (t : G.Record) (x : V d L) :
    colorOf G t x = .full ∨ colorOf G t x = .void ∨ colorOf G t x = .low := by
  unfold colorOf
  split_ifs <;> simp

lemma color_full (t : G.Record) (x : V d L) :
    colorOf G t x = .full ↔ x ∈ F G t := by
  unfold colorOf
  by_cases h : x ∈ F G t <;> by_cases hm : x ∈ mixed G t <;> simp [h,hm]

lemma color_mixed (t : G.Record) (x : V d L) :
    colorOf G t x = .low ↔ x ∈ mixed G t := by
  unfold colorOf
  by_cases h : x ∈ F G t
  · have hN := (Finset.mem_sdiff.mp h).2
    have hn : x ∉ mixed G t := by
      intro hm
      obtain ⟨hx,he⟩ := (in_cells G (s := t) (fun m => m = .thin ∨ m = .high) x).mp hm
      exact hN ((in_cells G (s := t) fine x).mpr ⟨hx,he.elim Or.inl (fun e => .inr (.inl e))⟩)
    simp [h,hn]
  simp [h]

lemma color_few (t : G.Record) {x : V d L} (hx : x ∈ G.centers 0)
    (hc : colorOf G t x = .void) : x ∈ few G t := by
  rcases in_some_class G t hx with hf|hm|ho|hv
  · rw [(color_full G t x).mpr hf] at hc
    contradiction
  · rw [(color_mixed G t x).mpr hm] at hc
    contradiction
  · exact Finset.mem_union_left _ ho
  exact Finset.mem_union_right _ hv

theorem contour_iso (hu : 0 < U) (t : G.Record) (X : Occupation d L)
    {m : ℕ} (hm : m*G.q ≤ L) (hx : x ∈ G.centers 0) :
    let Q := gridBox d L G.q m x
    fullCells G t Q * sparseCells G t Q ≤
      3^d.toNat * (m : ℝ)^(d.toNat+1) * pay G U t X Q := by
  intro Q
  rw [base_corners] at hx
  have hsub : Q ⊆ G.centers 0 := by
    rw [base_corners]
    exact gridBox_subset_corners G.grid.divides hx
  have h := signed_grid_bound G.grid hm hx (colorOf G t) (colors G t) (u G U X 0)
  have h₁ : Q.filter (fun a => colorOf G t a = .full) = Q ∩ F G t := by
    ext a
    simp [color_full]
  have h₂ : Q.filter (fun a => colorOf G t a ≠ .full) = Q \ F G t := by
    ext a
    simp [color_full]
  have hs := unit_volume_pos G hu 0
  have hρ := Sec1.rhoStarConst_pos d
  have hp (a : V d L) : 0 ≤ u G U X 0 a :=
    div_nonneg (n_nonnegative G X 0 a) (by positivity)
  dsimp only at h
  rw [h₁,h₂] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold pay
  refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) (by positivity)
  · rw [show Q ∩ mixed G t = Q.filter (fun a => colorOf G t a = .low) from by
      ext a; simp [color_mixed],Finset.sum_filter]
    simp only [abs_of_nonneg (hp _)]
    exact le_rfl
  rw [← h₁,Finset.sum_filter]
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases hf : colorOf G t a = .full
  · rw [ite_eq_left hf,show Q ∩ few G t = Q.filter (fun y => y ∈ few G t) from by
      ext y; simp,Finset.sum_filter]
    refine Finset.sum_le_sum fun y hy => ?_
    by_cases ht : colorOf G t a = .full ∧ colorOf G t y = .void ∧ torusMaxDist a y ≤ G.q
    · rw [ite_eq_left ht,ite_eq_left (color_few G t (hsub hy) ht.2.1)]
      exact (show ind (torusMaxDist a y ≤ G.q) = 1 from ite_eq_left ht.2.2).ge
    rw [ite_eq_right ht]
    split
    · exact ind_nonnegative _
    exact le_rfl
  simp [hf]

end FromZero.Contours
