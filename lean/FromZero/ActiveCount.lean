-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ChangeBounds
public import FromZero.Steps
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A] {X : Config A} {W : Weights A}

/-! ## Counting touched defects -/

/-- Bound an indicator sum by covering its holes and doublons separately. -/
private lemma defect_ind_sum_le (T : Config A) (H : Finset A)
    (P : Defect A → Prop)
    (hh : ∀ x, P (false,x) → x ∈ H)
    (hd : ∀ x, P (true,x) → (true,x) ∈ T) :
    (∑ u : Defect A, ind (P u)) ≤ ((H.card + (doubles T).card : ℕ) : ℝ) := by
  let D : Config A := Finset.univ.filter P
  have hH : holes D ⊆ H := by
    intro x hx
    have hx' : (false,x) ∈ D := (Finset.mem_filter.mp hx).2
    exact hh x (Finset.mem_filter.mp hx').2
  have hD : doubles D ⊆ doubles T := by
    intro x hx
    have hx' : (true,x) ∈ D := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hd x (Finset.mem_filter.mp hx').2⟩
  unfold ind
  rw [Finset.sum_boole]
  exact Nat.cast_le.mpr ((card_split D).1.trans
    (Nat.add_le_add (Finset.card_le_card hH) (Finset.card_le_card hD)))

omit [Fintype A] in
/-- A touched hole has a partner in T in one of the two matchings. -/
lemma touch_hole_mem_reached {T : Config A} {π τ : Pairs A} {x : A}
    (h : touch (false,x) T π τ) :
    x ∈ reached T π ∪ reached T τ := by
  apply Finset.mem_union.mpr
  rcases h.2 with ⟨v,hv,he⟩|⟨v,hv,he⟩
  · exact Or.inl (reaches (Or.symm he) hv)
  · exact Or.inr (reaches (Or.symm he) hv)

/-- Injectivity on the second coordinate, as used in `reached_le`,
allows at most one hole per doublon in each matching. The two
matchings may have different domains. -/
lemma reached_union_le {Y : Config A} {π τ : Pairs A}
    (hπ : Valid X π) (hτ : Valid Y τ) (T : Config A) :
    (reached T π ∪ reached T τ).card ≤ 2 * (doubles T).card := by
  rw [_root_.two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (reached_le hπ T) (reached_le hτ T))

/-- Two matchings contribute at most two holes per doublon.
The touched doublons themselves contribute at most one more copy. -/
lemma touch_sum_le {Y : Config A} {π τ : Pairs A}
    (hπ : Valid X π) (hτ : Valid Y τ) (T : Config A) :
    (∑ u : Defect A, ind (touch u T π τ)) ≤
      3 * ((doubles T).card : ℝ) := by
  refine (defect_ind_sum_le T (reached T π ∪ reached T τ)
    (fun u => touch u T π τ) (fun _ h => touch_hole_mem_reached h)
    (fun _ h => h.1)).trans ?_
  have hb := reached_union_le hπ hτ T
  have hc : (reached T π ∪ reached T τ).card + (doubles T).card ≤
      3 * (doubles T).card := by omega
  exact_mod_cast hc

/-- Across both steps the four matchings contribute at most four
holes per final doublon. A doublon touched in both steps is counted
only once. -/
lemma touch_or_sum_le {Y Z V₀ : Config A} {π τ p q : Pairs A}
    (hπ : Valid X π) (hτ : Valid Y τ)
    (hp : Valid Z p) (hq : Valid V₀ q) (T : Config A) :
    (∑ u : Defect A, ind (touch u T π τ ∨ touch u T p q)) ≤
      5 * ((doubles T).card : ℝ) := by
  let H := reached T π ∪ reached T τ
  let K := reached T p ∪ reached T q
  have hh (x : A) (h : touch (false,x) T π τ ∨ touch (false,x) T p q) :
      x ∈ H ∪ K := by
    rcases h with h|h
    · exact Finset.mem_union_left _ (touch_hole_mem_reached h)
    · exact Finset.mem_union_right _ (touch_hole_mem_reached h)
  refine (defect_ind_sum_le T (H ∪ K)
    (fun u => touch u T π τ ∨ touch u T p q) hh
    (fun _ h => h.elim And.left And.left)).trans ?_
  have hb := (Finset.card_union_le H K).trans
    (Nat.add_le_add (reached_union_le hπ hτ T) (reached_union_le hp hq T))
  have hc : (H ∪ K).card + (doubles T).card ≤ 5 * (doubles T).card := by
    omega
  exact_mod_cast hc

/-! ## Linearity and comparison for the two-step expectation -/

lemma stepMean_sum (W : Weights A) (X : Config A) (R : Rule A)
    {ι : Type} (I : Finset ι) (f : ι → Pairs A → Pairs A → Config A → ℝ) :
    (∑ i ∈ I, stepMean W X R (f i)) =
      stepMean W X R (fun π τ T => ∑ i ∈ I, f i π τ T) := by
  simp only [step_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]

lemma twoStep_sum (W : Weights A) (X : Config A) (R : Rule A)
    {ι : Type} (I : Finset ι)
    (f : ι → Pairs A → Pairs A → Pairs A → Pairs A → Config A → ℝ) :
    (∑ i ∈ I, twoStep W X R (f i)) =
      twoStep W X R (fun π τ p q T => ∑ i ∈ I, f i π τ p q T) := by
  unfold twoStep
  rw [stepMean_sum]
  apply congrArg (stepMean W X R)
  funext π τ T
  rw [← Finset.sum_div,Finset.sum_add_distrib,stepMean_sum,stepMean_sum]

lemma twoStep_factor (W : Weights A) (X : Config A) (R : Rule A) (k : ℝ)
    (f : Pairs A → Pairs A → Pairs A → Pairs A → Config A → ℝ) :
    twoStep W X R (fun π τ p q T => k * f π τ p q T) =
      k * twoStep W X R f := by
  unfold twoStep
  rw [← step_factor]
  apply congrArg (stepMean W X R)
  funext π τ T
  rw [step_factor,step_factor,← mul_add,mul_div_assoc]

/-- Comparison is needed only on valid matching draws along the two
possible successor rules. -/
lemma twoStep_mono (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {R : Rule A} (hr : R.valid X)
    {f g : Pairs A → Pairs A → Pairs A → Pairs A → Config A → ℝ}
    (h : ∀ π, Valid (X \ R.S) π → ∀ τ, Valid (X \ R.prior) τ → ∀ i : Bool,
      let r := R.next (grow R.S R.prior π τ) i
      ∀ p, Valid (X \ r.S) p → ∀ q, Valid (X \ r.prior) q →
        f π τ p q (grow r.S r.prior p q) ≤
          g π τ p q (grow r.S r.prior p q)) :
    twoStep W X R f ≤ twoStep W X R g := by
  unfold twoStep
  apply step_mono hw hs hr
  intro π hπ τ hτ
  have hn := (grow_properties hr hπ hτ).2.2.2.2
  have hi (i : Bool) := step_mono hw hs (hn i)
    (f := f π τ) (g := g π τ) (h π hπ τ hτ i)
  exact div_le_div_of_nonneg_right (add_le_add (hi true) (hi false)) (by norm_num)

/-! ## Linearity and comparison for the initial growth -/

lemma started_sum (W : Weights A) (X : Config A)
    {ι : Type} (I : Finset ι) (f : ι → Pairs A → Pairs A → Config A → ℝ) :
    (∑ i ∈ I, started W X (f i)) =
      started W X (fun π τ T => ∑ i ∈ I, f i π τ T) := by
  unfold started startMean
  rw [← mean_sum]
  apply congrArg (mean W X false)
  funext π
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← Finset.mul_sum,← mean_sum]

lemma started_factor (W : Weights A) (X : Config A) (k : ℝ)
    (f : Pairs A → Pairs A → Config A → ℝ) :
    started W X (fun π τ T => k * f π τ T) =
      k * started W X f := by
  simp_rw [started,start_as_mean,mean_pull,seedAvg_mul,mean_pull]

/-- Both original matchings are valid on X. The selected seed set
enters the comparison through the resulting first growth. -/
lemma started_mono (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) {f g : Pairs A → Pairs A → Config A → ℝ}
    (h : ∀ π, Valid X π → ∀ S ⊆ X, ∀ τ, Valid X τ →
      f π τ (firstSet π τ S) ≤ g π τ (firstSet π τ S)) :
    started W X f ≤ started W X g := by
  unfold started
  apply start_mono hw hs ha
  intro π hπ S hS
  apply mean_mono_valid W hw hs ha false
  exact h π hπ S hS

/-! ## Total activity -/

/-- The total two-step activity is bounded by five times the expected
number of doublons in the final growth. -/
theorem active_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {R : Rule A} (hr : R.valid X) :
    (∑ u : Defect A, active W X R u) ≤
      5 * twoStep W X R (fun _ _ _ _ T => (doubles T).card) := by
  unfold active
  rw [twoStep_sum,← twoStep_factor]
  apply twoStep_mono hw hs hr
  intro π hπ τ hτ i
  exact fun p hp q hq => touch_or_sum_le hπ hτ hp hq _

/-- The total activity at the start is bounded by three times the
expected number of doublons in the first growth. -/
theorem startActive_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) :
    (∑ u : Defect A, startActive W X u) ≤
      3 * started W X (fun _ _ T => (doubles T).card) := by
  unfold startActive
  rw [started_sum,← started_factor]
  apply started_mono hw hs ha
  intro π hπ S _ τ hτ
  exact touch_sum_le hπ hτ (firstSet π τ S)

end Match

end FromZero
