-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PairedCount
public import FromZero.FringeRead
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


open WeakExchange.Absorb Clean HubbardCoexistence.Phys
variable {T : SetOfSites d L} {a z : V d L} {h : ℕ} {ψ : Vec d L}

def nearCubes (G : Layout d L) (t : G.Record) :=
  thick G (contour G t) (G.M+1)

lemma near_support (ha : a ∈ nearCubes G t) (hx : G.grid.χ a x ≠ 0) :
    x ∈ collar G t := by
  obtain ⟨hc,z,hz,haz⟩ := Finset.mem_filter.mp ha
  rw [base_corners] at hc
  obtain ⟨y,hy,hxy⟩ := G.grid.support a hc x hx
  have hd : torusMaxDist (foot G x) a ≤ 1*G.q :=
    torusMaxDist_corners_le_of_mem_cube G.grid.positive G.grid.divides
      (Whitney.cornerOf_mem_corners _) hc (foot_mem G x) hy (by omega)
  refine Finset.mem_biUnion.mpr ⟨foot G x,Finset.mem_filter.mpr
    ⟨foot_center G x,z,hz,(Whitney.torusMaxDist_triangle _ a _).trans ?_⟩,foot_mem G x⟩
  rw [add_mul] at haz ⊢
  omega

def partners (G : Layout d L) (X : Occupation d L) (a : V d L) :=
  ∑ x, G.grid.χ a x ^ 2 * partnered d X x

lemma partners_nonneg (G : Layout d L) (ha : allowed (defects (d := d) X)) (z : V d L) :
    0 ≤ partners G X z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (partnered_nn ha _)

lemma partners_total (ha : allowed (defects (d := d) X)) (hT : T ⊆ nearCubes G t) :
    (∑ a ∈ T, partners G X a) ≤ 4 * selected (collar G t) X := by
  have hc : T ⊆ corners d L G.q := by
    rw [← base_corners]
    exact hT.trans (Finset.filter_subset _ _)
  refine le_trans ?_ ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (paired_price ha (collar G t)))
  unfold partners
  rw [Finset.sum_comm,← Finset.sum_subset (Finset.subset_univ (collar G t)) (f := fun x =>
    ∑ a ∈ T, G.grid.χ a x ^ 2 * partnered d X x) ?_]
  · refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (partnered_nn ha x)
      ((Finset.sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => sq_nonneg _)).trans_eq
        (G.grid.partition x))
  intro x _ hx
  refine Finset.sum_eq_zero fun a ha => ?_
  have hz : G.grid.χ a x = 0 := by_contra fun h => hx (near_support (hT ha) h)
  simp [hz]

def vacancyMass (G : Layout d L) (X : Occupation d L) (a : V d L) :=
  ∑ x ∈ emptySites X, G.grid.χ a x ^ 2

theorem vacancy_split (G : Layout d L) (X : Occupation d L) (a : V d L) :
    vacancyMass G X a = n G X 0 a + partners G X a := by
  simp only [n,base_profile,Match.count,partners,partnered,realProb,mul_sub,
    Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_mem,Finset.univ_inter,vacancyMass]
  ring

theorem all_holes (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hT : T ⊆ nearCubes G t) :
    avg (d := d) ψ (fun X => ∑ a ∈ T, vacancyMass G X a) -
      avg (d := d) ψ (fun X => ∑ a ∈ T, n G X 0 a) ∈
    Set.Icc 0 (4 * avg (d := d) ψ (selected (collar G t))) := by
  simp only [vacancy_split,Finset.sum_add_distrib,avg_plus,add_sub_cancel_left]
  have hp (X) (hx : ψ X ≠ 0) := (charge_allowed (d := d) hh
    (by_contra fun h => hx (hψ X h))).1
  constructor
  · have hzero : avg (d := d) ψ (fun _ => 0) = 0 := by simp [avg]
    refine hzero.symm.le.trans ?_
    exact avg_mono_on fun X hx => Finset.sum_nonneg fun z _ => partners_nonneg G (hp X hx) z
  rw [← avg_times]
  exact avg_mono_on fun X hx => partners_total (hp X hx) hT

end FromZero.Leaf
