-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalDensity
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

def zone (I : SetOfSites d L) (D : ℕ) :=
  Finset.univ.filter fun z => ∃ y ∈ I, torusMaxDist z y ≤ D

lemma in_zone {I : SetOfSites d L} {D : ℕ} :
    x ∈ zone I D ↔ ∃ y ∈ I, torusMaxDist x y ≤ D := by
  simp [zone]

lemma cutoff_dist (hx : x ∈ corners d L G.q) {z : V d L} (hz : G.grid.χ x z ≠ 0) :
    torusMaxDist x z ≤ 2*G.q := by
  obtain ⟨y,hy,hzy⟩ := G.grid.support _ hx _ hz
  have hxy := torusMaxDist_lt_of_mem_cube G.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) (self_mem_cube G.grid.positive x) hy
  refine (Whitney.torusMaxDist_triangle x y z).trans ?_
  rw [Whitney.torusMaxDist_comm y z]
  omega

lemma cover_marks (t : G.Record) (X : Occupation d L)
    {A I : SetOfSites d L} {D : ℕ} (hA : A ⊆ zone I D) :
    ∑ z ∈ A, realProb d X z ≤ (∑ y ∈ N G t, n G X 0 y) +
      ∑ y ∈ zone I (D + 2*G.q) ∩ F G t, n G X 0 y := by
  let B := zone I (D + 2*G.q) ∩ F G t
  let T := N G t ∪ B
  have hc (z : V d L) (hz : z ∈ A) : realProb d X z ≤ localSum G X z T := by
    rw [localSum,← Finset.sum_mul]
    apply le_mul_of_one_le_left (realProb_nonneg _)
    rw [← G.grid.partition z]
    have hs : (corners d L G.q).filter (fun y => G.grid.χ y z ≠ 0) ⊆ T := by
      intro y hy
      obtain ⟨hy,hχ⟩ := Finset.mem_filter.mp hy
      by_cases hN : y ∈ N G t
      · exact Finset.mem_union_left _ hN
      obtain ⟨a,ha,hd⟩ := in_zone.mp (hA hz)
      have hd' := cutoff_dist G hy hχ
      have hy' : y ∈ G.centers 0 := by rwa [base_corners]
      refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨in_zone.mpr
        ⟨a,ha,(Whitney.torusMaxDist_triangle y z a).trans ?_⟩,Finset.mem_sdiff.mpr ⟨hy',hN⟩⟩)
      omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun y _ => by by_cases h : G.grid.χ y z = 0 <;> simp [h]
  have hd : Disjoint (N G t) B := Finset.disjoint_left.mpr fun _ hn hh =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hh).2).2 hn
  refine (Finset.sum_le_sum hc).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ A) (fun _ _ _ => localSum_nonneg G _ _)).trans_eq ?_)
  rw [localSum_total,Finset.sum_union hd]

/-- The estimate holds on any region within D of the reference points I
if each such point is within E of some nonfull base cube. -/
theorem near_mass (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    {A I : SetOfSites d L} {D E R : ℕ} (hA : A ⊆ zone I D)
    (hI : I ⊆ zone (N G t) E) (hR : 3*(D+2*G.q) + 2*E ≤ R) :
    ∑ z ∈ A, realProb d X z ≤ (∑ y ∈ N G t, n G X 0 y) +
      fullCells G t (zone I R) * (3*(rhoStarConst d * G.scale U 0 ^ d.toNat)) := by
  refine (cover_marks G t X hA).trans (add_le_add le_rfl
    (local_full_count G hu hb ht hX ?_))
  intro z hz
  obtain ⟨a,ha,hza⟩ := in_zone.mp hz
  obtain ⟨y,hy,hay⟩ := in_zone.mp (hI ha)
  refine ⟨y,hy,fun v hv => in_zone.mpr ⟨a,ha,?_⟩⟩
  have hzy := Whitney.torusMaxDist_triangle z a y
  have hva := Whitney.torusMaxDist_triangle v z a
  omega

end FromZero.Contours
