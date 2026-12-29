-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadAmounts
public import FromZero.SeedMultiplier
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

/-- At level zero the nonfull read labels of a leaf are precisely
the fine labels. -/
lemma fine_iff_nonfull_zero (ht : t ∈ leaves G) (y : V d L) :
    fine (G.tag t 0 y) ↔ Labels.nonfull G t 0 y := by
  unfold Labels.nonfull
  constructor
  · cases G.tag t 0 y <;> simp [fine]
  · rintro ⟨hn,hm⟩
    rcases (tag_legal G ht hn).2.2 with hp|hp
    · exact (hm hp).elim
    · simpa using hp

/-- The nonfull indicator contributes once for each nonfull charged
block. The noise term contributes once for every charged block. -/
lemma leadingPart_eq_sum (G : Layout d L) (U b c A : ℝ) (t : G.Record)
    (X : Occupation d L) (i : ℕ) :
    leadingPart G U b c A t X i =
      ∑ y ∈ charged G U t X i,
        seedNodeWeight G U b c i (G.tag t i y) *
          (A / G.scale U 0 ^ 2 * G.scale U i ^ d.toNat) := by
  have hn : (∑ y ∈ charged G U t X i, Match.ind (G.tag t i y ≠ .full)) =
      nonfullCount G U t X i := by
    calc
      _ = ∑ _y ∈ (charged G U t X i).filter (fun y => G.tag t i y ≠ .full),
          (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : G.tag t i y = .full <;> simp [Match.ind,hy]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one,nonfullCount]
  have he : (∑ _y ∈ charged G U t X i, G.noise U b c i ^ 2) =
      G.noise U b c i ^ 2 * (charged G U t X i).card := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  unfold leadingPart seedNodeWeight
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,hn,he]
  exact mul_right_comm _ _ _

/-- Separate the threshold charge from the paths on the fine cells. -/
lemma fineBill_sum (G : Layout d L) (U ε F : ℝ) (t : G.Record)
    (X : Occupation d L) :
    (∑ y ∈ N G t, fineBill G U ε F 0 y X) =
      finePart G U F t X + F * (∑ y ∈ N G t, pathBill G U ε 0 y X) := by
  rw [finePart,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : 1/40 ≤ n G X 0 y <;>
    simp only [fineBill,Match.ind,hy,ite_true,ite_false,mul_one,mul_zero]

/-- The fine bill occurs only at level zero. The leading charge
and the weighted path bill occur at every level. -/
lemma debit_sum_level (ht : t ∈ leaves G) (U b c ε A B F : ℝ)
    (X : Occupation d L) (i : Fin (G.k+1)) :
    (∑ y ∈ G.centers i, debit G U b c ε A B F i y (t i y) X) =
      leadingPart G U b c A t X i +
      B * (∑ y ∈ G.centers i,
        if t i y = .none then 0 else
          seedNodeWeight G U b c i (t i y) * pathBill G U ε i y X) +
      if i.val = 0 then (∑ y ∈ N G t, fineBill G U ε F 0 y X) else 0 := by
  have hf (j : ℕ) :
      (if j = 0 then (∑ y ∈ N G t, fineBill G U ε F 0 y X) else 0) =
        ∑ y ∈ G.centers j, if G.tag t j y = .none then 0 else
          if j = 0 ∧ G.tag t j y ≠ .full then fineBill G U ε F j y X else 0 := by
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left (rfl : (0:ℕ) = 0),Labels.N,Labels.cells,Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hn : G.tag t 0 y = .none
      · simp [hn,fine]
      by_cases hm : G.tag t 0 y = .full
      · simp [hm,fine]
      have hy := (fine_iff_nonfull_zero ht y).mpr ⟨hn,hm⟩
      simp [hy,hn,hm]
    · simp [hj]
  rw [leadingPart_eq_sum,charged,Finset.sum_filter,Finset.mul_sum,hf i,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have htag : G.tag t i y = t i y := by
    rw [Layout.tag,dite_eq_left (show i.val ≤ G.k by omega)]
  rw [htag]
  by_cases hn : t i y = .none
  · simp [debit,hn]
  · by_cases hy : 1/2 ≤ u G U X i y <;>
      simp only [debit,mainBill,hn,hy,ne_eq,not_false_eq_true,true_and,ite_true,ite_false] <;> ring

/-- Exact decomposition of the accumulated debit before applying
the seed estimates. No sign assumptions on the prices are needed. -/
theorem debit_sum_eq (ht : t ∈ leaves G) (U b c ε A B F : ℝ)
    (X : Occupation d L) :
    accumulated G (debit G U b c ε A B F) t X =
      (∑ i : Fin (G.k+1), leadingPart G U b c A t X i) +
        finePart G U F t X +
        (B * (∑ i : Fin (G.k+1), ∑ y ∈ G.centers i,
          if t i y = .none then 0 else
            seedNodeWeight G U b c i (t i y) * pathBill G U ε i y X) +
         F * (∑ y ∈ N G t, pathBill G U ε 0 y X)) := by
  have hzero (v : ℝ) :
      (∑ i : Fin (G.k+1), if i.val = 0 then v else 0) = v := by
    let z : Fin (G.k+1) := ⟨0,Nat.zero_lt_succ G.k⟩
    have hz (i : Fin (G.k+1)) (hi : i ≠ z) : i.val ≠ 0 :=
      fun h => hi (Fin.ext h)
    calc
      _ = (if z.val = 0 then v else 0) :=
        Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
          (fun i _ hi => ite_eq_right (hz i hi))
      _ = v := ite_eq_left rfl
  unfold accumulated
  simp_rw [debit_sum_level ht U b c ε A B F X]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    hzero,fineBill_sum]
  exact add_add_add_comm _ _ _ _

/-- The weighted path bills of all read blocks are covered by the
path part of the actual record seed. -/
lemma weighted_pathBills_le (hu : 0 < U) (he : 0 ≤ ε) (b c : ℝ)
    (t : G.Record) (X : Occupation d L) :
    (∑ i : Fin (G.k+1), ∑ y ∈ G.centers i,
      if t i y = .none then 0 else
        seedNodeWeight G U b c i (t i y) * pathBill G U ε i y X) ≤
      pathPart G U b c ε t X := by
  have hε : 0 ≤ ε * exchangeJ U :=
    mul_nonneg he (div_nonneg (by norm_num) hu.le)
  calc
    _ = polaronR d U ^ 2 *
        (∑ i : Fin (G.k+1), ∑ y ∈ G.centers i,
          if t i y = .none then 0 else
            seedNodeWeight G U b c i (t i y) *
              (blockPaths G i y X + ε * exchangeJ U * blockCountAt G i y X)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hn : t i y = .none
      · simp [hn]
      · rw [ite_eq_right hn,ite_eq_right hn,pathBill]
        exact mul_left_comm _ _ _
    _ ≤ _ := by
      rw [pathPart,mul_assoc (polaronR d U ^ 2) (Real.sqrt U)]
      exact mul_le_mul_of_nonneg_left
        (read_pathCost_add_count_le G hu b c t X hε) (sq_nonneg _)

/-- Proposition 5.3. Sum the leaf debits, charging both families of
path bills to the common seed with their respective coefficients. -/
theorem debit_sum_le (hu : 0 < U) (he : 0 ≤ ε) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (ht : t ∈ leaves G)
    (hw : ∀ m : Mark, m ≠ .full → 1 ≤ seedNodeWeight G U b c 0 m) :
    accumulated G (debit G U b c ε A B F) t X ≤
      (∑ i : Fin (G.k+1), leadingPart G U b c A t X i) +
        finePart G U F t X + (B+F) * pathPart G U b c ε t X := by
  rw [debit_sum_eq ht,add_mul B F]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (weighted_pathBills_le hu he b c t X) hB)
    (mul_le_mul_of_nonneg_left (fine_paths hu b c ε he t X hw) hF))

end FromZero.Record
