-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Full
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U : ℝ} {s : G.Record}

def boundaryF (s : G.Record) :=
  (F G s).filter fun x => ∃ y ∈ few G s, torusMaxDist x y ≤ G.q

def border (s : G.Record) := mixed G s ∪ boundaryF G s

lemma border_sub (s : G.Record) : border G s ⊆ G.centers 0 := by
  intro x hx
  rcases Finset.mem_union.mp hx with hm|hb
  · exact ((in_cells G (s := s) (fun m => m = .thin ∨ m = .high) x).mp hm).1
  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1

lemma border_card (hu : 0 < U) (s : G.Record) (X : Occupation d L) :
    ((border G s).card:ℝ) ≤ P G U s X := by
  have hp := unit_volume_pos G hu 0
  have hr := Sec1.rhoStarConst_pos d
  have hm : mixed G s ⊆ G.centers 0 := (Finset.subset_union_left).trans (border_sub G s)
  have hf : F G s ⊆ G.centers 0 := Finset.sdiff_subset
  have ho : few G s ⊆ G.centers 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ((in_cells G (s := s) (· = .low) x).mp h).1
    · exact ((in_cells G (s := s) (· = .negative) x).mp h).1
  have hmix : ((mixed G s).card:ℝ) ≤ ∑ x ∈ mixed G s, (1 + u G U X 0 x) := by
    simpa using (Finset.sum_le_sum (s := mixed G s) fun x _ =>
      (show (1:ℝ) ≤ 1 + u G U X 0 x from le_add_of_nonneg_right
        (div_nonneg (n_nonnegative G X 0 x) (by positivity))))
  have hcross : ((boundaryF G s).card:ℝ) ≤
      ∑ x ∈ F G s, ∑ y ∈ few G s, ind (torusMaxDist x y ≤ G.q) := by
    have he (x : V d L) : (if ∃ y ∈ few G s, torusMaxDist x y ≤ G.q then (1:ℝ) else 0)
        ≤ ∑ y ∈ few G s, ind (torusMaxDist x y ≤ G.q) := by
      have hn (y : V d L) (_ : y ∈ few G s) : 0 ≤ ind (torusMaxDist x y ≤ G.q) := by
        unfold ind
        split <;> simp
      split
      · rename_i hh
        obtain ⟨y,hy,hxy⟩ := hh
        simpa [ind,hxy] using Finset.single_le_sum hn hy
      · exact Finset.sum_nonneg hn
    simpa [boundaryF] using Finset.sum_le_sum (s := F G s) fun x _ => he x
  rw [P,pay,Finset.inter_eq_right.mpr hm,Finset.inter_eq_right.mpr hf,Finset.inter_eq_right.mpr ho]
  have hcard : ((border G s).card:ℝ) ≤ (mixed G s).card + ((boundaryF G s).card:ℝ) := by
    exact_mod_cast Finset.card_union_le (mixed G s) (boundaryF G s)
  exact le_trans (hcard.trans (add_le_add hmix hcross)) (le_add_of_nonneg_right (by positivity))

lemma intermediate {x y : V d L} {r : ℕ}
    (hx : x ∈ G.centers 0) (hy : y ∈ G.centers 0) (hd : torusMaxDist x y ≤ (r+1)*G.q) :
    ∃ z ∈ G.centers 0, torusMaxDist x z ≤ G.q ∧ torusMaxDist z y ≤ r*G.q := by
  rw [base_corners] at hx hy ⊢
  obtain ⟨k,hk,rfl⟩ := near_offset (r := r+1) G.grid.positive G.grid.divides hx hy hd
  let v := fun j => max (-(r:ℤ)) (min (r:ℤ) (k j))
  have hv (j) : -(r:ℤ) ≤ v j ∧ v j ≤ r := by unfold v; omega
  have hw (j) : -((1:ℕ):ℤ) ≤ (k - v) j ∧ (k-v) j ≤ (1:ℕ) := by
    have := hk j
    simp only [Pi.sub_apply,v]
    omega
  refine ⟨stepBy G.q y v,step_corner G.grid.divides hy v,?_,step_distance y hv⟩
  have h := step_distance (q := G.q) (r := 1) (stepBy G.q y v) hw
  rw [near,← stepBy_add,add_sub_cancel,one_mul] at h
  exact h

lemma near_border {x y : V d L} (hx : x ∈ F G s) (hy : y ∈ N G s)
    (r : ℕ) (hd : torusMaxDist x y ≤ r*G.q) :
    ∃ z ∈ border G s, torusMaxDist x z ≤ r*G.q := by
  obtain ⟨hy',hyn⟩ := (in_cells G (s := s) fine y).mp hy
  induction r generalizing x with
  | zero =>
    have he : x = y := Whitney.torusMaxDist_eq_zero.mp (by simpa using hd)
    exact ((Finset.mem_sdiff.mp hx).2 (he.symm ▸ hy)).elim
  | succ r ih =>
    obtain ⟨z,hz,hxz,hzy⟩ := intermediate G (Finset.mem_sdiff.mp hx).1 hy' hd
    by_cases hn : z ∈ N G s
    · have hf := ((in_cells G (s := s) fine _).mp hn).2
      by_cases hm : z ∈ mixed G s
      · exact ⟨z,Finset.mem_union_left _ hm,hxz.trans (Nat.le_mul_of_pos_left _ (by omega))⟩
      have hnot : ¬ (G.tag s 0 z = .thin ∨ G.tag s 0 z = .high) :=
        fun h => hm ((in_cells G (s := s) _ z).mpr ⟨hz,h⟩)
      have hlow : z ∈ few G s := by
        apply Finset.mem_union.mpr
        rcases hf with ht|ht|ht|ht
        · exact (hnot (.inl ht)).elim
        · exact (hnot (.inr ht)).elim
        · exact .inl ((in_cells G (s := s) (· = .low) _).mpr ⟨hz,ht⟩)
        · exact .inr ((in_cells G (s := s) (· = .negative) _).mpr ⟨hz,ht⟩)
      exact ⟨x,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,z,hlow,hxz⟩),
        by rw [Whitney.torusMaxDist_self]; omega⟩
    · obtain ⟨w,hw,hzw⟩ := ih (Finset.mem_sdiff.mpr ⟨hz,hn⟩) hzy
      refine ⟨w,hw,(Whitney.torusMaxDist_triangle x z w).trans ?_⟩
      rw [Nat.succ_mul]
      omega

lemma boundary_volume (hu : 0 < U) (s : G.Record) (X : Occupation d L) (r : ℕ) :
    ((F G s ∩ thick G (N G s) r).card : ℝ) ≤
      ((2*r+1 : ℕ) : ℝ)^d.toNat * P G U s X := by
  have hsub : F G s ∩ thick G (N G s) r ⊆
      (border G s).biUnion (neighborhood d G.q r) := by
    intro x hx
    obtain ⟨hf,ht⟩ := Finset.mem_inter.mp hx
    obtain ⟨hc,y,hy,hxy⟩ := Finset.mem_filter.mp ht
    obtain ⟨z,hz,hxz⟩ := near_border G hf hy r hxy
    have hzc := border_sub G s hz
    rw [base_corners] at hc hzc
    obtain ⟨k,hk,he⟩ := near_offset (r := r) G.grid.positive G.grid.divides hc hzc hxz
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr
      ⟨k,Fintype.mem_piFinset.mpr (fun j => Finset.mem_Icc.mpr (hk j)),he.symm⟩⟩
  have hnat := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => neighborhood_card z))
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at hnat
  exact (show ((F G s ∩ thick G (N G s) r).card:ℝ) ≤
    ((2*r+1:ℕ):ℝ)^d.toNat * (border G s).card by exact_mod_cast hnat).trans
      (mul_le_mul_of_nonneg_left (border_card G hu s X) (by positivity))

end FromZero
