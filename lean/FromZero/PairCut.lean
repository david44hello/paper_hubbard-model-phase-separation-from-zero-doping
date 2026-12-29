-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalMove
public import FromZero.SeedGain
public import FromZero.Split
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-! ## The far-pair seeds of Section 8.1, Step 3 -/

/-- No single marks are selected. A pair at distance at least `t`
is selected with probability exactly `1/2`. -/
def pairCut (d : Dim) (L : ℕ) [NeZero L] (t : ℝ) : Seeds (V d L) where
  single := fun _ => 0
  pair := fun x y =>
    1/2 * min 1 (((1 + distance (d := d) x y) / (1+t)) ^ (d.toNat+1))

variable {d : Dim} {L : ℕ} [NeZero L] {t : ℝ}

lemma pairCut_bounded (ht : 0 ≤ t) : (pairCut d L t).bounded := by
  constructor
  · intro x
    exact ⟨le_rfl, by norm_num [pairCut]⟩
  · intro x y
    have hxy := distance_nonneg (d := d) x y
    dsimp only [pairCut]
    exact ⟨mul_nonneg (by norm_num) (le_min zero_le_one (by positivity)),
      mul_le_of_le_one_right (by norm_num) (min_le_left _ _)⟩

/-- The diagonal seed rate is spatially constant, including at `t = 0`. -/
lemma pairCut_base (ht : 0 ≤ t) (x : V d L) :
    (pairCut d L t).base x = 1/2 * (1 / (1+t)) ^ (d.toNat+1) := by
  have h : 1 / (1+t) ≤ 1 :=
    (div_le_one (by positivity : 0 < 1+t)).mpr (le_add_of_nonneg_right ht)
  dsimp only [Seeds.base,pairCut]
  rw [distance_self (d := d) x,add_zero,
    min_eq_right (pow_le_one₀ (by positivity) h)]

/-- Exact total diagonal seed contribution in the cleaning estimate. -/
theorem pairCut_base_sum (ht : 0 ≤ t) :
    (∑ x, (pairCut d L t).base x) =
      (torusSites d L : ℝ) * (1/2 * (1 / (1+t)) ^ (d.toNat+1)) := by
  have hcard : Fintype.card (V d L) = torusSites d L := by
    simp [V,Site,torusSites]
  simp_rw [pairCut_base (d := d) (L := L) ht]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard]

lemma pairCut_base_le_pair (ht : 0 ≤ t) (x y : V d L) :
    (pairCut d L t).base x ≤ (pairCut d L t).pair x y := by
  dsimp only [Seeds.base,pairCut]
  rw [distance_self (d := d) x,add_zero]
  refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by norm_num)
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (distance_nonneg (d := d) x y))
      (by positivity)) _

lemma pairCut_pair_of_le (ht : 0 ≤ t) {x y : V d L}
    (hxy : t ≤ distance (d := d) x y) :
    (pairCut d L t).pair x y = 1/2 := by
  have h : 1 ≤ (1 + distance (d := d) x y) / (1+t) :=
    (one_le_div (by positivity : 0 < 1+t)).mpr (add_le_add le_rfl hxy)
  dsimp only [pairCut]
  rw [min_eq_left (one_le_pow₀ h),mul_one]

/-! ## Uniform comparison under changes of both endpoints -/

private lemma pairCut_one_add_le (x y z : V d L) :
    1 + distance (d := d) x z ≤
      (1 + distance (d := d) x y) * (1 + distance (d := d) y z) := by
  rw [add_mul,one_mul,mul_add,mul_one]
  linarith only [distance_triangle (d := d) x y z,
    mul_nonneg (distance_nonneg (d := d) x y) (distance_nonneg (d := d) y z)]

/-- Truncation at one preserves a multiplicative upper bound
whose factor is at least one. -/
private lemma pairCut_min_le (n : ℕ) {a b K : ℝ}
    (ha : 0 ≤ a) (hK : 1 ≤ K) (h : a ≤ K*b) :
    1/2 * min 1 (a^n) ≤ K^n * (1/2 * min 1 (b^n)) := by
  have hp := pow_le_pow_left₀ ha h n
  rw [mul_pow] at hp
  rw [mul_left_comm (K^n)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_min_of_nonneg _ _ (pow_nonneg (zero_le_one.trans hK) n),mul_one]
  exact min_le_min (one_le_pow₀ hK) hp

/-- The endpoint comparison holds with coefficient one and exponent
`d+1` at each endpoint, uniformly in the cutoff and the torus size. -/
theorem pairCut_pair_le (ht : 0 ≤ t) (x y u v : V d L) :
    (pairCut d L t).pair u v ≤
      (1 + distance (d := d) x u) ^ (d.toNat+1) *
      (1 + distance (d := d) y v) ^ (d.toNat+1) *
      (pairCut d L t).pair x y := by
  have hx : 1 ≤ 1 + distance (d := d) x u :=
    le_add_of_nonneg_right (distance_nonneg (d := d) x u)
  have hy : 1 ≤ 1 + distance (d := d) y v :=
    le_add_of_nonneg_right (distance_nonneg (d := d) y v)
  have huv := distance_nonneg (d := d) u v
  dsimp only [pairCut]
  rw [← mul_pow]
  refine pairCut_min_le (d.toNat+1) (by positivity)
    (one_le_mul_of_one_le_of_one_le hx hy) ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := pairCut_one_add_le (d := d) u x v
  rw [distance_comm (d := d) u x] at h
  refine h.trans ?_
  rw [mul_assoc,mul_comm (1 + distance (d := d) y v)]
  exact mul_le_mul_of_nonneg_left
    (pairCut_one_add_le (d := d) x y v) (zero_le_one.trans hx)

/-- The same seeds work for every radius, every comparison constant
at least two and every admissible single-mark modulus. -/
theorem pairCut_good_of_le (ht : 0 ≤ t) (r : ℕ) {C κ : ℝ}
    (hC : 2 ≤ C) (hκ : κ ∈ Set.Icc (0:ℝ) 1) :
    (pairCut d L t).good d.toNat r (distance (d := d)) C κ := by
  have hb := pairCut_bounded (d := d) (L := L) ht
  have hC' : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 2).trans hC
  have hD (a b : V d L) : 1 ≤ 1 + distance (d := d) a b :=
    le_add_of_nonneg_right (distance_nonneg (d := d) a b)
  have hp (a b : V d L) (k : ℕ) :
      0 ≤ (1 + distance (d := d) a b)^k :=
    pow_nonneg (zero_le_one.trans (hD a b)) k
  have hpow (a b : V d L) :
      (1 + distance (d := d) a b) ^ (d.toNat+1) ≤
        (1 + distance (d := d) a b) ^ (2*d.toNat+2) :=
    pow_le_pow_right₀ (hD a b) (by omega)
  have hbase (x y : V d L) :
      (pairCut d L t).base y = (pairCut d L t).base x :=
    (pairCut_base (d := d) ht y).trans (pairCut_base (d := d) ht x).symm
  refine ⟨hb,hκ,?_,?_,?_,?_,?_⟩
  · intro x y _
    simp [pairCut]
  · intro x y
    simp [pairCut]
  · intro x y u v
    refine (pairCut_pair_le (d := d) ht x y u v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hb.2 x y).1
    refine mul_le_mul ?_ (hpow y v) (hp y v _)
      (mul_nonneg (zero_le_one.trans hC') (hp x u _))
    exact (hpow x u).trans (le_mul_of_one_le_left (hp x u _) hC')
  · intro x y
    rw [hbase x y,← two_mul]
    exact mul_le_mul hC (pairCut_base_le_pair (d := d) ht x y)
      (hb.2 x x).1 (zero_le_one.trans hC')
  · intro x y
    rw [hbase x y]
    exact le_mul_of_one_le_left (hb.2 x x).1
      (one_le_mul_of_one_le_of_one_le hC' (one_le_pow₀ (hD x y)))

/-- Section 8.1, Step 3. The explicit constants are `C = 2` and `κ = 0`,
independently of `t`, `r`, `d` and `L`. -/
theorem pairCut_good (ht : 0 ≤ t) (r : ℕ) :
    (pairCut d L t).good d.toNat r (distance (d := d)) 2 0 :=
  pairCut_good_of_le (d := d) (L := L) ht r le_rfl ⟨le_rfl,zero_le_one⟩

/-! ## Counting far pairs by the stopped gain -/

/-- Include pairs at the cutoff, where the seed probability is already `1/2`. -/
def farPairs (t : ℝ) (π : Pairs (V d L)) : Pairs (V d L) :=
  π.filter fun p => t ≤ distance (d := d) p.1 p.2

/-- Any subcollection of far pairs contributes half its cardinality
to the pair seed sum. The remaining terms are nonnegative. -/
lemma pairCut_card_le (ht : 0 ≤ t) {π F : Pairs (V d L)}
    (hF : F ⊆ π) (hfar : ∀ p ∈ F, t ≤ distance (d := d) p.1 p.2) :
    (F.card : ℝ) ≤ 2 * ∑ p ∈ π, (pairCut d L t).pair p.1 p.2 := by
  have hb := pairCut_bounded (d := d) (L := L) ht
  calc
    _ = ∑ _p ∈ F, (1:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = 2 * ∑ p ∈ F, (pairCut d L t).pair p.1 p.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [pairCut_pair_of_le (d := d) ht (hfar p hp)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hF
        (fun p _ _ => (hb.2 p.1 p.2).1)) (by norm_num)

lemma farPairs_card_le (ht : 0 ≤ t) (π : Pairs (V d L)) :
    ((farPairs (d := d) t π).card : ℝ) ≤
      2 * ∑ p ∈ π, (pairCut d L t).pair p.1 p.2 := by
  refine pairCut_card_le (d := d) ht (Finset.filter_subset _ _) ?_
  exact fun p hp => (Finset.mem_filter.mp hp).2

/-- With the Boolean flag set to false the matching distribution
depends only on the kernel. -/
lemma mean_law_false_eq_bare (s : Seeds (V d L)) (X : Config (V d L))
    (f : Pairs (V d L) → ℝ) :
    mean (law (d := d) s) X false f = mean (bare (d := d)) X false f := by
  simp [mean,partition,FromZero.Match.weight,law,bare]

/-- A selection may depend on the matching. Its containment and
distance conditions need only hold on valid matchings. -/
theorem mean_far_selection_le_stopped (ht : 0 ≤ t)
    {X : Config (V d L)} (ha : allowed X)
    (F : Pairs (V d L) → Pairs (V d L))
    (hF : ∀ π, Valid X π → F π ⊆ π)
    (hfar : ∀ π, Valid X π → ∀ p ∈ F π, t ≤ distance (d := d) p.1 p.2) :
    mean (law (d := d) (pairCut d L t)) X false
        (fun π => ((F π).card : ℝ)) ≤
      2 * stopped (law (d := d) (pairCut d L t)) X := by
  have hs := pairCut_bounded (d := d) (L := L) ht
  have hw : ∀ x y, 0 < (law (d := d) (pairCut d L t)).w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d) (L := L))
      (distance_nonneg (d := d) (L := L))
  have hg := torus_pair_seed_gain (d := d) (s := pairCut d L t) hs ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
  rw [← mean_mul]
  apply mean_mono_valid (law (d := d) (pairCut d L t)) hw hs ha false
  intro π hv
  exact pairCut_card_le (d := d) ht (hF π hv) (hfar π hv)

/-- The expected number of pairs of length at least `t` is bounded
by twice the expected stopped doublon count. -/
theorem mean_farPairs_le_stopped (ht : 0 ≤ t)
    {X : Config (V d L)} (ha : allowed X) :
    mean (law (d := d) (pairCut d L t)) X false
        (fun π => ((farPairs (d := d) t π).card : ℝ)) ≤
      2 * stopped (law (d := d) (pairCut d L t)) X := by
  refine mean_far_selection_le_stopped (d := d) ht ha
    (farPairs (d := d) t) ?_ ?_
  · exact fun _ _ => Finset.filter_subset _ _
  · exact fun _ _ _ hp => (Finset.mem_filter.mp hp).2

/-- The same bound for the bare matching distribution used in the
charge estimates. The constant two is independent of the cutoff. -/
theorem bare_mean_farPairs_le_stopped (ht : 0 ≤ t)
    {X : Config (V d L)} (ha : allowed X) :
    mean (bare (d := d)) X false
        (fun π => ((farPairs (d := d) t π).card : ℝ)) ≤
      2 * stopped (law (d := d) (pairCut d L t)) X := by
  rw [← mean_law_false_eq_bare (d := d) (pairCut d L t)]
  exact mean_farPairs_le_stopped (d := d) ht ha

/-- Strict-cutoff version for a decomposition into distances
at most `t` and distances greater than `t`. -/
theorem bare_mean_strict_farPairs_le_stopped (ht : 0 ≤ t)
    {X : Config (V d L)} (ha : allowed X) :
    mean (bare (d := d)) X false
        (fun π => ((π.filter fun p => t < distance (d := d) p.1 p.2).card : ℝ)) ≤
      2 * stopped (law (d := d) (pairCut d L t)) X := by
  rw [← mean_law_false_eq_bare (d := d) (pairCut d L t)]
  refine mean_far_selection_le_stopped (d := d) ht ha
    (fun π => π.filter fun p => t < distance (d := d) p.1 p.2) ?_ ?_
  · exact fun _ _ => Finset.filter_subset _ _
  · intro π _ p hp
    exact (Finset.mem_filter.mp hp).2.le

end Match

end FromZero
