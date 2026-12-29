-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadAmounts
public import FromZero.SeedMultiplier
public import FromZero.FineCount
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}
variable {t : G.Record} {i : ℕ} {δ a : ℝ}

/-- Assign each pair charge to its first coordinate. The resulting
nonnegative prices dominate every restricted payment and sum exactly
to the global payment over the base centers. -/
lemma exists_pay_price (hu : 0 < U) (t : G.Record) (X : Occupation d L) :
    ∃ p : V d L → ℝ, (∀ x, 0 ≤ p x) ∧
      (∀ Q : SetOfSites d L, pay G U t X Q ≤ ∑ x ∈ Q, p x) ∧
      (∑ x ∈ G.centers 0, p x) = Labels.P G U t X := by
  let p (x : V d L) : ℝ :=
    (if x ∈ mixed G t then 1 + u G U X 0 x else 0) +
    (if x ∈ Labels.F G t then
      ∑ y ∈ few G t, Match.ind (torusMaxDist x y ≤ G.q) else 0) +
    (if x ∈ occupied G t then 1 / G.scale U 0 ^ d.toNat else 0)
  have hsum (Q : SetOfSites d L) :
      (∑ x ∈ Q, p x) =
        (∑ x ∈ Q ∩ mixed G t, (1 + u G U X 0 x)) +
        (∑ x ∈ Q ∩ Labels.F G t, ∑ y ∈ few G t,
          Match.ind (torusMaxDist x y ≤ G.q)) +
        ((Q ∩ occupied G t).card : ℝ) / G.scale U 0 ^ d.toNat := by
    simp only [p,Finset.sum_add_distrib,Finset.sum_ite_mem]
    simp only [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  refine ⟨p,?_,?_,?_⟩
  · intro x
    have hs := unit_volume_pos G hu 0
    have hr := Sec1.rhoStarConst_pos d
    have hx : 0 ≤ u G U X 0 x :=
      div_nonneg (n_nonnegative G X 0 x) (by positivity)
    unfold p
    refine add_nonneg (add_nonneg (ite_nonneg ?_ le_rfl)
      (ite_nonneg ?_ le_rfl)) (ite_nonneg ?_ le_rfl)
    · exact add_nonneg zero_le_one hx
    · exact Finset.sum_nonneg fun y _ => Match.ind_nonnegative _
    · exact div_nonneg zero_le_one (pow_nonneg hs.le _)
  · intro Q
    rw [hsum,Labels.pay]
    refine add_le_add (add_le_add le_rfl ?_) le_rfl
    refine Finset.sum_le_sum fun x _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun y _ _ => Match.ind_nonnegative _)
  · have hf : few G t ⊆ G.centers 0 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact ((in_cells G (s := t) (· = .low) x).mp hx).1
      exact ((in_cells G (s := t) (· = .negative) x).mp hx).1
    rw [hsum,Labels.P,Labels.pay,Finset.inter_eq_right.mpr hf]

/-- The front is the level-zero neighborhood on the grid whose
spacing is the side of an i-block. -/
lemma front_card_le (hi : i ≤ G.k) {z : V d L} (hz : z ∈ G.centers i) :
    (G.front i z).card ≤ 3 ^ d.toNat := by
  have hL : blockSide (G.sideAt i) 0 ∣ L := by
    rw [blockSide_zero]
    exact level_dvd G hi
  have hz' : z ∈ corners d L (blockSide (G.sideAt i) 0) := by
    rw [blockSide_zero]
    exact hz
  simpa only [neighborBlocks,blockSide_zero,Layout.front,Layout.centers] using
    card_neighborBlocks_le hL hz'

/-- By symmetry of the distance each center occurs in at most
three to the power d fronts at its level. -/
lemma sum_front_le (hi : i ≤ G.k) (f : V d L → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ y ∈ G.centers i, ∑ z ∈ G.front i y, f z ≤
      3^d.toNat * ∑ z ∈ G.centers i, f z := by
  simp only [Layout.front,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have he : (G.centers i).filter (fun y => torusMaxDist z y ≤ G.sideAt i) =
      G.front i z := by
    unfold Layout.front
    refine Finset.filter_congr fun y _ => ?_
    rw [Whitney.torusMaxDist_comm z y]
  rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast front_card_le hi hz) (hf z)

/-- The base sets of distinct centers in a front are disjoint.
Consequently summation over a triple splits exactly over its front. -/
lemma sum_triple_front (hi : i ≤ G.k) (f : V d L → ℝ) (y : V d L) :
    ∑ x ∈ G.triple i y, f x =
      ∑ z ∈ G.front i y, ∑ x ∈ G.baseSet i z, f x := by
  have hsub : G.front i y ⊆ G.centers i := Finset.filter_subset _ _
  have hd : (G.front i y : Set (V d L)).PairwiseDisjoint
      (subCorners d L G.q (G.sideAt i)) :=
    subCorners_disjoint_on (level_dvd G hi) hsub
  rw [Layout.triple]
  apply Finset.sum_biUnion
  intro z hz z' hz' hne
  change Disjoint (G.baseSet i z) (G.baseSet i z')
  rw [block_membership G hi (hsub hz),block_membership G hi (hsub hz')]
  exact hd hz hz' hne

/-- Proposition 5.3. The payments over the blocks of a fixed level
are bounded by the global payment. -/
theorem pay_base_sum (hu : 0 < U) (hi : i ≤ G.k) (t : G.Record) (X : Occupation d L) :
    ∑ y ∈ G.centers i, pay G U t X (G.baseSet i y) ≤ Labels.P G U t X := by
  obtain ⟨p,_,hle,htotal⟩ := exists_pay_price (G := G) hu t X
  rw [← htotal,base_corners G,decompose_corners G p hi]
  exact Finset.sum_le_sum fun y _ => hle (G.baseSet i y)

/-- Proposition 5.3. Summing over triples costs at most the
multiplicity of the block neighborhoods. -/
theorem pay_triple_sum (hu : 0 < U) (hi : i ≤ G.k) (t : G.Record) (X : Occupation d L) :
    ∑ y ∈ G.centers i, pay G U t X (G.triple i y) ≤ 3^d.toNat * Labels.P G U t X := by
  obtain ⟨p,hp,hle,htotal⟩ := exists_pay_price (G := G) hu t X
  let f (z : V d L) := ∑ x ∈ G.baseSet i z, p x
  have hf (z : V d L) : 0 ≤ f z := Finset.sum_nonneg fun x _ => hp x
  rw [← htotal,base_corners G,decompose_corners G p hi]
  refine le_trans ?_ (sum_front_le hi f hf)
  refine Finset.sum_le_sum fun y _ => (hle (G.triple i y)).trans_eq ?_
  exact sum_triple_front hi p y

end FromZero.Record
