-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Circuit
public import ExactHubbard.Assembly
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Family d L}

/-- Every nonzero generator term meeting the region is contained in it. -/
def ClosedRegion (A : Family d L) (W : SetOfSites d L) : Prop :=
  ∀ T, A T ≠ 0 → (T ∩ W).Nonempty → T ⊆ W

/-- A nonzero bracket term comes from two intersecting nonzero terms. -/
lemma bracket_support {S : SetOfSites d L} (hn : bracket A B S ≠ 0) :
    ∃ T F : SetOfSites d L, A T ≠ 0 ∧ B F ≠ 0 ∧
      T ∪ F = S ∧ (T ∩ F).Nonempty := by
  by_contra hc
  apply hn
  refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun F _ => ?_
  split
  · rename_i h
    by_cases ht : A T = 0
    · simp [ht]
    by_cases hf : B F = 0
    · simp [hf]
    exact (hc ⟨T,F,ht,hf,h⟩).elim
  · rfl

/-- Trace a nonzero iterated commutator back to one initial support.
Every closed region containing that initial support contains the output. -/
theorem adPower_support (A B : Family d L) (k : ℕ) :
    ∀ S : SetOfSites d L, adPower A B k S ≠ 0 →
      ∃ R : SetOfSites d L, B R ≠ 0 ∧ R ⊆ S ∧
        ∀ W, ClosedRegion A W → R ⊆ W → S ⊆ W := by
  induction k with
  | zero =>
    intro S hn
    exact ⟨S,hn,Finset.Subset.refl _,fun _ _ h => h⟩
  | succ k ih =>
    intro S hn
    rw [adPower] at hn
    obtain ⟨T,F,ht,hf,hu,hm⟩ := bracket_support hn
    obtain ⟨R,hr,hrf,hR⟩ := ih F hf
    rw [← hu]
    refine ⟨R,hr,hrf.trans Finset.subset_union_right,?_⟩
    intro W hw hrw
    have hfw := hR W hw hrw
    obtain ⟨x,hx⟩ := hm
    obtain ⟨hxt,hxf⟩ := Finset.mem_inter.mp hx
    have htw : T ⊆ W :=
      hw T ht ⟨x,Finset.mem_inter.mpr ⟨hxt,hfw hxf⟩⟩
    exact Finset.union_subset htw hfw

/-- A fixed closed region is preserved at every commutator order. -/
theorem adPower_subset {W : SetOfSites d L} (hw : ClosedRegion A W)
    (hb : ∀ F, B F ≠ 0 → F ⊆ W) (k : ℕ) (S : SetOfSites d L)
    (hn : adPower A B k S ≠ 0) : S ⊆ W := by
  obtain ⟨R,hr,_,h⟩ := adPower_support A B k S hn
  exact h W hw (hb R hr)

theorem adPower_zero_of_not_subset {W : SetOfSites d L} (hw : ClosedRegion A W)
    (hb : ∀ F, B F ≠ 0 → F ⊆ W) (k : ℕ) (S : SetOfSites d L)
    (hs : ¬ S ⊆ W) : adPower A B k S = 0 := by
  by_contra hn
  exact hs (adPower_subset hw hb k S hn)

/-- Each initial support may have its own closed region. The resulting
size bound is independent of the number of commutators. -/
theorem adPower_zero_of_regions {m r : ℕ}
    (hW : ∀ R : SetOfSites d L, B R ≠ 0 →
      ∃ W : SetOfSites d L, R ⊆ W ∧ ClosedRegion A W ∧ W.card ≤ m * R.card)
    (hb : ∀ R : SetOfSites d L, r < R.card → B R = 0)
    (k : ℕ) (S : SetOfSites d L) (hs : m * r < S.card) :
    adPower A B k S = 0 := by
  by_contra hn
  obtain ⟨R,hr,_,h⟩ := adPower_support A B k S hn
  obtain ⟨W,hrw,hw,hc⟩ := hW R hr
  have hsize := Finset.card_le_card (h W hw hrw)
  have hr' : R.card ≤ r := le_of_not_gt fun hbig => hr (hb R hbig)
  exact hs.not_ge (hsize.trans (hc.trans (Nat.mul_le_mul_left m hr')))

lemma ClosedRegion.union {W X : SetOfSites d L}
    (hw : ClosedRegion A W) (hx : ClosedRegion A X) :
    ClosedRegion A (W ∪ X) := by
  intro T ht hm
  obtain ⟨y,hy⟩ := hm
  obtain ⟨hyt,hyu⟩ := Finset.mem_inter.mp hy
  rcases Finset.mem_union.mp hyu with hyw | hyx
  · exact (hw T ht ⟨y,Finset.mem_inter.mpr ⟨hyt,hyw⟩⟩).trans
      Finset.subset_union_left
  · exact (hx T ht ⟨y,Finset.mem_inter.mpr ⟨hyt,hyx⟩⟩).trans
      Finset.subset_union_right

/-- A site belongs to at most one nonzero term of a disjoint layer.
An uncovered site is itself a closed region. -/
lemma layer_site_region (ha : Layer A) (x : V d L) :
    ∃ W : SetOfSites d L, x ∈ W ∧ ClosedRegion A W ∧ W.card ≤ 3 := by
  by_cases h : ∃ T : SetOfSites d L, A T ≠ 0 ∧ x ∈ T
  · obtain ⟨T,ht,hx⟩ := h
    refine ⟨T,hx,?_,(ha.2.1 T).2 ht⟩
    intro F hf hm
    have he : F = T := by
      by_contra hne
      exact Finset.not_disjoint_iff_nonempty_inter.mpr hm
        (ha.2.2 F T hf ht hne)
    subst F
    exact Finset.Subset.refl _
  · refine ⟨{x},by simp,?_,by simp⟩
    intro T ht hm
    obtain ⟨y,hy⟩ := hm
    obtain ⟨hyt,hyx⟩ := Finset.mem_inter.mp hy
    rw [Finset.mem_singleton.mp hyx] at hyt
    exact (h ⟨T,ht,hyt⟩).elim

/-- Take a union of closed regions, one for each initial site.
The three-site bound on layer terms gives a factor of three. -/
theorem layer_region (ha : Layer A) (R : SetOfSites d L) :
    ∃ W : SetOfSites d L, R ⊆ W ∧ ClosedRegion A W ∧
      W.card ≤ 3 * R.card := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨∅,Finset.empty_subset _,?_,by simp⟩
    intro T _ hm
    obtain ⟨x,hx⟩ := hm
    exact (Finset.notMem_empty x (Finset.mem_inter.mp hx).2).elim
  | @insert x R hx ih =>
    obtain ⟨W,hr,hw,hc⟩ := ih
    obtain ⟨X,hxX,hX,hxc⟩ := layer_site_region ha x
    refine ⟨X ∪ W,?_,hX.union hw,?_⟩
    · exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union.mpr (Or.inl hxX),hr.trans Finset.subset_union_right⟩
    · rw [Finset.card_insert_of_notMem hx]
      have hu := Finset.card_union_le X W
      omega

/-- Uniform support bound for all powers of a single disjoint layer. -/
theorem adPower_layer_zero {r : ℕ} (ha : Layer A)
    (hb : ∀ R : SetOfSites d L, r < R.card → B R = 0)
    (k : ℕ) (S : SetOfSites d L) (hs : 3 * r < S.card) :
    adPower A B k S = 0 :=
  adPower_zero_of_regions (m := 3) (fun R _ => layer_region ha R) hb k S hs

/-- The sum of the operator norms over the finite torus.
This quantity is used only to establish convergence at fixed volume. -/
def sumOnorm (A : Family d L) : ℝ :=
  ∑ S, onorm (d := d) (A S)

lemma sumOnorm_bracket_le (A B : Family d L) :
    sumOnorm (bracket A B) ≤ 2 * sumOnorm A * sumOnorm B := by
  let c (T F : SetOfSites d L) :=
    2 * onorm (d := d) (A T) * onorm (d := d) (B F)
  have hc (T F : SetOfSites d L) : 0 ≤ c T F := by
    unfold c onorm
    positivity
  have hS (S : SetOfSites d L) :
      onorm (d := d) (bracket A B S) ≤
        ∑ T, ∑ F, if T ∪ F = S then c T F else 0 := by
    simp only [bracket_pairs,onorm,map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F _ => ?_)
    by_cases hu : T ∪ F = S
    · simp only [ite_eq_left hu]
      unfold atPair
      split
      · exact commutator_norm (d := d) (A T) (B F)
      · rw [map_zero,norm_zero]
        exact hc T F
    · simp [hu]
  have hsum : (∑ S : SetOfSites d L, ∑ T, ∑ F,
      if T ∪ F = S then c T F else 0) = ∑ T, ∑ F, c T F := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  unfold sumOnorm
  refine (Finset.sum_le_sum (s := Finset.univ) (fun S _ => hS S)).trans_eq ?_
  rw [hsum]
  simp only [c,← Finset.mul_sum,← Finset.sum_mul]

lemma sumOnorm_adPower_le (A B : Family d L) (k : ℕ) :
    sumOnorm (adPower A B k) ≤ (2 * sumOnorm A)^k * sumOnorm B := by
  induction k with
  | zero => simp [adPower]
  | succ k ih =>
    have ha : 0 ≤ sumOnorm A := by
      unfold sumOnorm
      exact Finset.sum_nonneg fun T _ => onorm_nonneg (d := d) (A T)
    rw [adPower,pow_succ',mul_assoc]
    exact (sumOnorm_bracket_le A (adPower A B k)).trans
      (mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num) ha))

/-- Absolute convergence at each support for arbitrary finite-volume
families. The factorial absorbs the exponential growth in commutator order. -/
theorem probeTerm_summable (A B : Family d L) (S : SetOfSites d L) :
    Summable (fun k => LinearMap.toContinuousLinearMap (probeTerm A B k S)) := by
  let : CompleteSpace (Vec d L →L[ℂ] Vec d L) := clm_complete (Vec d L)
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (2 * sumOnorm A)).mul_right (sumOnorm B)) ?_
  intro k
  have hs : onorm (d := d) (adPower A B k S) ≤ sumOnorm (adPower A B k) := by
    unfold sumOnorm
    exact Finset.single_le_sum (f := fun F => onorm (d := d) (adPower A B k F))
      (fun F _ => onorm_nonneg (d := d) (adPower A B k F)) (Finset.mem_univ S)
  simp only [probeTerm,Pi.smul_apply,map_smul,norm_smul,norm_inv,Complex.norm_natCast]
  rw [div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs.trans (sumOnorm_adPower_le A B k))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The local Lie series sums to the existing family `probeImage`
without a smallness hypothesis at fixed volume. -/
theorem probeImage_sums (A B : Family d L) :
    SumsTo (probeTerm A B) (probeImage A B) := by
  intro S
  have he : LinearMap.toContinuousLinearMap (probeImage A B S) =
      ∑' k, LinearMap.toContinuousLinearMap (probeTerm A B k S) := by
    apply ContinuousLinearMap.ext
    intro ψ
    rfl
  rw [he]
  exact (probeTerm_summable A B S).hasSum

lemma sumsTo_zero_at {f : ℕ → Family d L} {S : SetOfSites d L}
    (hs : SumsTo f B) (hz : ∀ k, f k S = 0) : B S = 0 := by
  have he := (hs S).unique
    (show HasSum (fun k => LinearMap.toContinuousLinearMap (f k S)) 0
      from by simp [hz])
  exact LinearMap.toContinuousLinearMap.injective (he.trans (map_zero _).symm)

lemma probeImage_zero_of_adPower_zero {S : SetOfSites d L}
    (hz : ∀ k, adPower A B k S = 0) : probeImage A B S = 0 := by
  refine sumsTo_zero_at (probeImage_sums A B) ?_
  intro k
  simp [probeTerm,hz]

theorem probeImage_zero_of_not_subset {W : SetOfSites d L}
    (hw : ClosedRegion A W) (hb : ∀ F, B F ≠ 0 → F ⊆ W)
    (S : SetOfSites d L) (hs : ¬ S ⊆ W) :
    probeImage A B S = 0 :=
  probeImage_zero_of_adPower_zero fun k =>
    adPower_zero_of_not_subset hw hb k S hs

theorem probeImage_zero_of_regions {m r : ℕ}
    (hW : ∀ R : SetOfSites d L, B R ≠ 0 →
      ∃ W : SetOfSites d L, R ⊆ W ∧ ClosedRegion A W ∧ W.card ≤ m * R.card)
    (hb : ∀ R : SetOfSites d L, r < R.card → B R = 0)
    (S : SetOfSites d L) (hs : m * r < S.card) :
    probeImage A B S = 0 :=
  probeImage_zero_of_adPower_zero fun k =>
    adPower_zero_of_regions hW hb k S hs

/-- The infinite series for a single layer preserves the same support
bound as each of its finite-order terms. -/
theorem probeImage_layer_zero {r : ℕ} (ha : Layer A)
    (hb : ∀ R : SetOfSites d L, r < R.card → B R = 0)
    (S : SetOfSites d L) (hs : 3 * r < S.card) :
    probeImage A B S = 0 :=
  probeImage_zero_of_adPower_zero fun k =>
    adPower_layer_zero ha hb k S hs

/-- Subtracting any finite initial segment of the Lie series preserves
the support bound on the remaining error family. -/
theorem probeImage_tail_layer_zero {r : ℕ} (ha : Layer A)
    (hb : ∀ R : SetOfSites d L, r < R.card → B R = 0)
    (j : ℕ) (S : SetOfSites d L) (hs : 3 * r < S.card) :
    (probeImage A B - ∑ i ∈ Finset.range j, probeTerm A B i) S = 0 := by
  refine sumsTo_zero_at ((probeImage_sums A B).drop j) ?_
  intro k
  rw [probeTerm,Pi.smul_apply,adPower_layer_zero ha hb (k+j) S hs,smul_zero]

/-- A single layer admits a supported family representing the exact
conjugate, with the factor-four cutoff suitable for iteration. -/
theorem layer_conjugation_support {r : ℕ} (ha : Layer A)
    (hA : SupportedFamily A) (hB : SupportedFamily B)
    (hb : ∀ R : SetOfSites d L, r < R.card → B R = 0) :
    SupportedFamily (probeImage A B) ∧
    (∀ S : SetOfSites d L, 4 * r < S.card → probeImage A B S = 0) ∧
    clTotal (probeImage A B) =
      NormedSpace.exp (clTotal A) * clTotal B * NormedSpace.exp (-clTotal A) := by
  have hs := probeImage_sums A B
  have hp : ∀ k, SupportedFamily (probeTerm A B k) :=
    fun k => (hA.power hB k).scale ((k.factorial:ℂ)⁻¹)
  refine ⟨SupportedFamily.hasSum hp hs,?_,hs.total.unique (conjugation_sum hA hB)⟩
  intro S hS
  exact probeImage_layer_zero ha hb S (by omega)

end Circuit

end FromZero
