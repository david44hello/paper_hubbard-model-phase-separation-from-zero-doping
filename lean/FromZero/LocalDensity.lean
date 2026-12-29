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

/-- A full terminal block meeting the test region lies entirely in the
larger region. The separation from every nonfull cube controls its side. -/
lemma deep_cover (ht : t ∈ leaves G)
    (hi : i+1 ≤ G.k) (hx : x ∈ G.centers (i+1))
    (hr : G.tag t (i+1) x ≠ .none) (he : ¬ G.expanded t (i+1) x)
    {z y : V d L} (hz : z ∈ G.baseSet (i+1) x) (hy : y ∈ N G t)
    {v : V d L} (hv : v ∈ G.baseSet (i+1) x) :
    torusMaxDist v z ≤ 2 * torusMaxDist z y := by
  rw [block_membership G hi hx] at hz hv
  have hd := torusMaxDist_lt_of_mem_cube (side_pos G _)
    (Nat.le_of_dvd (NeZero.pos _) (level_dvd G hi))
    (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hz).2
  by_contra! h
  have ha : G.active t (i+1) x := ⟨hi,Nat.succ_pos _,hx,hr,he⟩
  exact (Finset.mem_filter.mp ht).2.2 _ _ ⟨ha,.inr
    ⟨y,hy,y,self_mem_cube G.grid.positive _,z,(Finset.mem_filter.mp hz).2,
      by rw [Whitney.torusMaxDist_comm]; omega⟩⟩

/-- The full part of a test region is paid at bounded density on
any enlargement containing the terminal blocks meeting that region. -/
lemma local_block_count (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    {A B : SetOfSites d L}
    (hAB : ∀ z ∈ A, ∃ y ∈ N G t, ∀ v, torusMaxDist v z ≤ 2 * torusMaxDist z y → v ∈ B)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i) (hr : G.tag t i x ≠ .none) :
    ∑ z ∈ G.baseSet i x, (if z ∈ A ∩ F G t then n G X 0 z else 0) ≤
      ∑ z ∈ G.baseSet i x, (if z ∈ B ∩ F G t then
        3*(rhoStarConst d * G.scale U 0 ^ d.toNat) else 0) := by
  have hρ := Sec1.rhoStarConst_pos d
  have hq := unit_volume_pos G hu 0
  induction i generalizing x with
  | zero =>
    have hbal := block_balance G hu hb hX ht hi hx hr
    rw [base_zero,Finset.sum_singleton,imbalance] at hbal
    rw [base_zero,Finset.sum_singleton,Finset.sum_singleton]
    split
    · rename_i hz
      obtain ⟨ha,hf⟩ := Finset.mem_inter.mp hz
      obtain ⟨y,_,hy⟩ := hAB _ ha
      have hB := hy x (by rw [torusMaxDist_self]; omega)
      rw [ite_eq_left (Finset.mem_inter.mpr ⟨hB,hf⟩)]
      rw [ite_eq_left hf] at hbal
      exact sub_nonpos.mp hbal
    split <;> positivity
  | succ i ih =>
    by_cases he : G.expanded t (i+1) x
    · rw [decompose_children G _ hi hx,decompose_children G _ hi hx]
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
      exact ih (by omega) ha (children_read G ht hi hx he a ha ha')
    obtain ⟨hf,hsub⟩ := internal_full G ht hi hx hr he
    by_cases ha : ∃ z ∈ G.baseSet (i+1) x, z ∈ A
    · obtain ⟨z,hz,hza⟩ := ha
      obtain ⟨y,hy,hB⟩ := hAB _ hza
      refine le_trans ?_ ((full_base_bound G hu hb hX hi hx hf).trans ?_)
      · refine Finset.sum_le_sum fun v _ => ?_
        split
        · exact le_rfl
        exact n_nonnegative G X 0 v
      refine Finset.sum_le_sum fun v hv => ?_
      have hvB := hB v (deep_cover G ht hi hx hr he hz hy hv)
      rw [ite_eq_left (Finset.mem_inter.mpr ⟨hvB,hsub hv⟩)]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' : z ∉ A := fun h => ha ⟨z,hz,h⟩
    simp only [Finset.mem_inter,hz',false_and,ite_false]
    split <;> positivity

lemma local_full_count (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    {A B : SetOfSites d L}
    (hAB : ∀ z ∈ A, ∃ y ∈ N G t, ∀ v, torusMaxDist v z ≤ 2 * torusMaxDist z y → v ∈ B) :
    ∑ z ∈ A ∩ F G t, n G X 0 z ≤
      fullCells G t B * (3*(rhoStarConst d * G.scale U 0 ^ d.toNat)) := by
  have hsub (D : SetOfSites d L) : D ∩ F G t ⊆ corners d L G.q := by
    rw [← base_corners]
    exact Finset.inter_subset_right.trans Finset.sdiff_subset
  have h := Finset.sum_le_sum (s := G.centers G.k) fun x hx =>
    local_block_count G hu hb ht hX hAB le_rfl hx (top_read G ht hx)
  rw [← decompose_corners G _ le_rfl,← decompose_corners G _ le_rfl,
    Finset.sum_ite_mem,Finset.sum_ite_mem,Finset.inter_eq_right.mpr (hsub A),
    Finset.inter_eq_right.mpr (hsub B),Finset.sum_const,nsmul_eq_mul] at h
  exact h

end FromZero.Contours
