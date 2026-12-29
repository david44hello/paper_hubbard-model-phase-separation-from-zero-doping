-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProof
public import FromZero.InsertProof
public import FromZero.DiscountCover
public import FromZero.TailHoles
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {X B : Config A} {R : Rule A}
    {dist : A → A → ℝ} {r : ℕ} {C : ℝ}

/-! ## The probability of a prescribed seed configuration -/

lemma seedWeight_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (T : Config A) (P : Pairs A) : 0 ≤ seedWeight W T P := by
  unfold seedWeight
  exact mul_nonneg
    (Finset.prod_nonneg fun p _ => mul_nonneg (hw p.1 p.2).le (hs.2 p.1 p.2).1)
    (Finset.prod_nonneg fun x _ => (hs.1 x).1)

/-- Fixing the seed configuration leaves a common sum of selected
weights and the tilted partition function of its complement. -/
lemma startProb_eq_seed_partition (W : Weights A) {T : Config A}
    (hz : 0 < partition W X false) (ht : T ⊆ X) :
    startProb W X T =
      ((∑ P ∈ matchings T, seedWeight W T P) * partition W (X \ T) true) /
        partition W X false := by
  rw [eq_div_iff hz.ne',startProb,startMean_mul_partition W hz,
    Finset.sum_eq_single_of_mem T (Finset.mem_powerset.mpr ht)]
  · simp [ind,partition,Finset.sum_mul]
  intro S _ hS
  simp [ind,hS]

/-! ## Balanced additions on complementary configurations -/

/-- A disjoint balanced addition preserves the inequality between
the numbers of doublons and holes in both directions. -/
lemma allowed_union_balanced_iff (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card) :
    allowed (X ∪ B) ↔ allowed X := by
  refine ⟨?_,fun ha => allowed_union ha hd hb⟩
  intro ha
  have he : holes (X ∪ B) = holes X ∪ holes B := by ext x; simp [holes]
  have hf : doubles (X ∪ B) = doubles X ∪ doubles B := by ext x; simp [doubles]
  have hdd : Disjoint (doubles X) (doubles B) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp hd (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  rw [allowed,he,hf,Finset.card_union_of_disjoint hdd] at ha
  have h := ha.trans (Finset.card_union_le (holes X) (holes B))
  unfold allowed
  omega

/-- A matching would account for every doublon and leave a
nonnegative number of single marks. -/
lemma partition_eq_zero_of_not_allowed (W : Weights A)
    (ha : ¬ allowed X) (t : Bool) : partition W X t = 0 := by
  unfold partition
  refine Finset.sum_eq_zero fun π hπ => ?_
  have hv : Valid X π := (Finset.mem_filter.mp hπ).2
  have hm := marks_card hv
  exfalso
  apply ha
  unfold allowed
  omega

/-- The partition comparison extends to configurations without
matchings, since both partition functions then vanish. -/
lemma partition_comparable_addition
    (hl : ∀ Y, allowed Y → LocalBound W dist r C Y)
    (hb : addition dist r X B) (t : Bool) :
    Comparable C (partition W X t) (partition W (X ∪ B) t) := by
  by_cases ha : allowed X
  · exact (((hl X ha).2 B hb).2 t).1
  have hy : ¬ allowed (X ∪ B) := fun h =>
    ha ((allowed_union_balanced_iff hb.1 hb.2.2.1).mp h)
  rw [partition_eq_zero_of_not_allowed W ha t,
    partition_eq_zero_of_not_allowed W hy t]
  simp [Comparable]

/-- The unhit seed estimate of Proposition 4.1. For a seed set
contained in the original configuration, one factor of C controls
the tilted complementary partition and the other controls the
original normalization. -/
theorem seed_unhit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hc : 0 < C)
    (hl : ∀ Y, allowed Y → LocalBound W dist r C Y) (hb : addition dist r X B)
    (ha : allowed X) (T : Config A) (ht : T ⊆ X) :
    startProb W (X ∪ B) T ≤ C^2 * startProb W X T := by
  have hz := partition_pos W hw hs ha false
  have hz' := partition_pos W hw hs (allowed_union ha hb.1 hb.2.2.1) false
  have ht' : T ⊆ X ∪ B := ht.trans Finset.subset_union_left
  have hseed : 0 ≤ ∑ P ∈ matchings T, seedWeight W T P :=
    Finset.sum_nonneg fun P _ => seedWeight_nonneg hw hs T P
  have hrest := partition_nonneg W (fun x y => (hw x y).le) hs (X \ T) true
  have hden := (partition_comparable_addition hl hb false).1
  have hnum := (partition_comparable_addition hl (addition_rest hb T) true).2
  rw [startProb_eq_seed_partition W hz' ht',startProb_eq_seed_partition W hz ht,
    remove_before_union (hb.1.mono_left ht)]
  refine ratio_of_fiber hz hz' hc.le (mul_nonneg hseed hrest) hden ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hnum hseed

end Match

end FromZero
