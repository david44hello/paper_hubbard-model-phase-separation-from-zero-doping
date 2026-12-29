-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Continuation
public import FromZero.ActiveCount
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Average a rule cost over the growth and the fair choice of successor. -/
def nextMean (W : Weights A) (X : Config A) (f : Rule A → ℝ) (R : Rule A) :=
  stepMean W X R fun _ _ T => (f (R.next T true) + f (R.next T false))/2

def later (W : Weights A) (X : Config A) (f : Rule A → ℝ) : ℕ → Rule A → ℝ
  | 0, R => f R
  | j+1, R => nextMean W X (later W X f j) R

/-- The current cost has weight one. Each subsequent step halves the weight. -/
def discount (W : Weights A) (X : Config A) (f : Rule A → ℝ) (R : Rule A) :=
  ∑' j : ℕ, (1/2:ℝ)^j * later W X f j R

variable {W : Weights A} {X : Config A} {R : Rule A}

/-! ## Finite horizons -/

lemma nextMean_mono (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) {f g : Rule A → ℝ} (hh : ∀ S, S.valid X → f S ≤ g S) :
    nextMean W X f R ≤ nextMean W X g R := by
  unfold nextMean
  apply step_mono hw hs hr
  intro π hπ τ hτ
  have hv := (grow_properties hr hπ hτ).2.2.2.2
  exact div_le_div_of_nonneg_right
    (add_le_add (hh _ (hv true)) (hh _ (hv false))) (by norm_num)

lemma nextMean_nonnegative (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) {f : Rule A → ℝ} (hf : ∀ S, S.valid X → 0 ≤ f S) :
    0 ≤ nextMean W X f R := by
  have h := nextMean_mono hw hs hr (f := fun _ => 0) (g := f) hf
  simpa only [nextMean,add_self_div_two,step_const hw hs hr] using h

lemma later_mono (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (j : ℕ) {f g : Rule A → ℝ}
    (hh : ∀ S, S.valid X → f S ≤ g S) :
    later W X f j R ≤ later W X g j R := by
  induction j generalizing R with
  | zero => exact hh R hr
  | succ j ih =>
    rw [later,later]
    exact nextMean_mono hw hs hr fun _ hS => ih hS

/-- A cost depending only on the current set recovers the original
finite-horizon expectation. -/
lemma later_config (W : Weights A) (X : Config A) (g : Config A → ℝ)
    (j : ℕ) (R : Rule A) :
    later W X (fun S => g S.S) j R = future W X g j R := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    simp only [later,nextMean,future,ih]

lemma later_const (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (j : ℕ) (c : ℝ) :
    later W X (fun _ => c) j R = c :=
  (later_config W X (fun _ => c) j R).trans
    (horizon_const hw hs hr j (c := c) (g := fun _ => c) (fun _ _ => rfl))

lemma later_abs_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (j : ℕ) {f : Rule A → ℝ} {C : ℝ}
    (hf : ∀ S, S.valid X → |f S| ≤ C) :
    |later W X f j R| ≤ C := by
  have hl := later_mono hw hs hr j (f := fun _ => -C) (g := f)
    (fun S hS => (abs_le.mp (hf S hS)).1)
  have hu := later_mono hw hs hr j (f := f) (g := fun _ => C)
    (fun S hS => (abs_le.mp (hf S hS)).2)
  rw [later_const hw hs hr] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

lemma nextMean_sum (W : Weights A) (X : Config A) (R : Rule A)
    {ι : Type} (I : Finset ι) (f : ι → Rule A → ℝ) :
    (∑ i ∈ I, nextMean W X (f i) R) =
      nextMean W X (fun S => ∑ i ∈ I, f i S) R := by
  unfold nextMean
  rw [stepMean_sum]
  apply congrArg (stepMean W X R)
  funext π τ T
  rw [← Finset.sum_div,Finset.sum_add_distrib]

lemma later_sum (W : Weights A) (X : Config A) (j : ℕ) (R : Rule A)
    {ι : Type} (I : Finset ι) (f : ι → Rule A → ℝ) :
    (∑ i ∈ I, later W X (f i) j R) =
      later W X (fun S => ∑ i ∈ I, f i S) j R := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    simp only [later,nextMean_sum W X R I (fun i => later W X (f i) j),ih]

lemma nextMean_factor (W : Weights A) (X : Config A) (R : Rule A)
    (k : ℝ) (f : Rule A → ℝ) :
    nextMean W X (fun S => k * f S) R = k * nextMean W X f R := by
  unfold nextMean
  rw [← step_factor]
  apply congrArg (stepMean W X R)
  funext π τ T
  rw [← mul_add,mul_div_assoc]

lemma later_factor (W : Weights A) (X : Config A) (j : ℕ) (R : Rule A)
    (k : ℝ) (f : Rule A → ℝ) :
    later W X (fun S => k * f S) j R = k * later W X f j R := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    have he : later W X (fun S => k * f S) j =
        fun S => k * later W X f j S := funext ih
    rw [later,later,he,nextMean_factor]

lemma later_nextMean (W : Weights A) (X : Config A) (f : Rule A → ℝ)
    (j : ℕ) (R : Rule A) :
    later W X (nextMean W X f) j R = later W X f (j+1) R := by
  induction j generalizing R with
  | zero => simp only [later,nextMean]
  | succ j ih =>
    simp only [later,nextMean,ih]

/-! ## Convergence and order of the discounted expectation -/

/-- Every rule is determined by two finite configurations and two bits.
The resulting uniform bound applies to signed costs as well. -/
lemma discount_summable (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (f : Rule A → ℝ) :
    Summable (fun j : ℕ => (1/2:ℝ)^j * later W X f j R) := by
  let encodeRule : Rule A → Config A × Config A × Bool × Bool :=
    fun S => (S.S,S.prior,S.a,S.b)
  let decodeRule : Config A × Config A × Bool × Bool → Rule A :=
    fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  have hi : Function.LeftInverse decodeRule encodeRule := fun _ => rfl
  let : Fintype (Rule A) := Fintype.ofInjective encodeRule hi.injective
  obtain ⟨C,hC⟩ := (Set.finite_range (fun S => |f S|)).bddAbove
  have hb (S : Rule A) (_ : S.valid X) : |f S| ≤ C :=
    hC (Set.mem_range_self S)
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right C
  refine Summable.of_norm_bounded hg fun j => ?_
  rw [Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^j)]
  exact mul_le_mul_of_nonneg_left (later_abs_le hw hs hr j hb) (by positivity)

theorem discount_mono (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) {f g : Rule A → ℝ} (hh : ∀ S, S.valid X → f S ≤ g S) :
    discount W X f R ≤ discount W X g R := by
  unfold discount
  refine (discount_summable hw hs hr f).tsum_le_tsum ?_
    (discount_summable hw hs hr g)
  intro j
  exact mul_le_mul_of_nonneg_left (later_mono hw hs hr j hh) (by positivity)

lemma discount_const (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (c : ℝ) :
    discount W X (fun _ => c) R = 2*c := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right c
  rw [show (1-(1/2:ℝ))⁻¹ = 2 by norm_num] at h
  unfold discount
  simp_rw [later_const hw hs hr]
  exact h.tsum_eq

theorem discount_nonnegative (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) {f : Rule A → ℝ} (hf : ∀ S, S.valid X → 0 ≤ f S) :
    0 ≤ discount W X f R := by
  have h := discount_mono hw hs hr (f := fun _ => 0) (g := f) hf
  simpa only [discount_const hw hs hr,mul_zero] using h

/-- A finite collection of costs may be summed before discounting. -/
theorem discount_sum (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) {ι : Type} (I : Finset ι) (f : ι → Rule A → ℝ) :
    (∑ i ∈ I, discount W X (f i) R) =
      discount W X (fun S => ∑ i ∈ I, f i S) R := by
  unfold discount
  rw [← Summable.tsum_finsetSum (fun i _ => discount_summable hw hs hr (f i))]
  refine tsum_congr fun j => ?_
  rw [← Finset.mul_sum,later_sum]

lemma discount_factor (W : Weights A) (X : Config A) (R : Rule A)
    (k : ℝ) (f : Rule A → ℝ) :
    discount W X (fun S => k * f S) R = k * discount W X f R := by
  unfold discount
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [later_factor]
  exact mul_left_comm _ _ _

/-! ## Exchange with the successor distribution -/

/-- Exchange the geometric series with a finite weighted sum.
Only the terms of nonzero weight need individual convergence proofs. -/
lemma discount_finset_mean {ι : Type} (D : Finset ι)
    (p : ι → ℝ) (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ D, p i ≠ 0 →
      HasSum (fun j : ℕ => (1/2:ℝ)^j * f j i) (g i)) :
    (∑' j : ℕ, (1/2:ℝ)^j * ∑ i ∈ D, p i * f j i) =
      ∑ i ∈ D, p i * g i := by
  have hp (i : ι) (hi : i ∈ D) :
      HasSum (fun j : ℕ => p i * ((1/2:ℝ)^j * f j i)) (p i * g i) := by
    by_cases hz : p i = 0
    · simp only [hz,zero_mul]
      exact hasSum_zero
    exact (h i hi hz).mul_left (p i)
  calc
    _ = ∑' j : ℕ, ∑ i ∈ D, p i * ((1/2:ℝ)^j * f j i) := by
      refine tsum_congr fun j => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ i ∈ D, p i * g i := by
      rw [Summable.tsum_finsetSum (fun i hi => (hp i hi).summable)]
      exact Finset.sum_congr rfl fun i hi => (hp i hi).tsum_eq

/-- The series starting one step later averages the discounted cost
of the two valid successors on the support of the growth law. -/
lemma discount_tail (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (f : Rule A → ℝ) :
    (∑' j : ℕ, (1/2:ℝ)^j * later W X f (j+1) R) =
      nextMean W X (discount W X f) R := by
  simp_rw [later,nextMean,← step_prob_sum hw hs hr]
  refine discount_finset_mean X.powerset (stepProb W X R)
    (fun j T =>
      (later W X f j (R.next T true) + later W X f j (R.next T false))/2)
    (fun T =>
      (discount W X f (R.next T true) + discount W X f (R.next T false))/2) ?_
  intro T _ hT
  have h (i : Bool) :
      HasSum (fun j : ℕ => (1/2:ℝ)^j * later W X f j (R.next T i))
        (discount W X f (R.next T i)) :=
    (discount_summable hw hs (stepProb_next_valid hw hs hr hT i) f).hasSum
  simp only [← mul_div_assoc,mul_add]
  simpa only [div_eq_mul_inv,Pi.add_apply] using
    ((h true).add (h false)).mul_right (2:ℝ)⁻¹

theorem discount_equation (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (f : Rule A → ℝ) :
    discount W X f R = f R + (1/2:ℝ) * nextMean W X (discount W X f) R := by
  refine (discount_summable hw hs hr f).tsum_eq_zero_add.trans ?_
  rw [← discount_tail hw hs hr f,← tsum_mul_left]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [pow_zero,one_mul,later]
  refine tsum_congr fun j => ?_
  rw [pow_succ' (1/2:ℝ) j,mul_assoc]

lemma discount_nextMean (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) (f : Rule A → ℝ) :
    discount W X (nextMean W X f) R = nextMean W X (discount W X f) R := by
  rw [← discount_tail hw hs hr f]
  simp only [discount,later_nextMean]

/-- Dropping a nonnegative current cost and shifting the horizon
increases the discounted expectation by at most a factor of two. -/
lemma discount_nextMean_le (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) {f : Rule A → ℝ} (hf : 0 ≤ f R) :
    discount W X (nextMean W X f) R ≤ 2 * discount W X f R := by
  rw [discount_nextMean hw hs hr]
  linarith only [discount_equation hw hs hr f,hf]

/-! ## Discounted activity -/

/-- The two-step activity bound costs two shifts of the geometric
series. The five copies in `active_total` therefore give twenty copies
of the discounted doublon count. -/
theorem discount_active_total (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hr : R.valid X) :
    (∑ u : Defect A, discount W X (fun S => active W X S u) R) ≤
      20 * discount W X (fun S => (doubles S.S).card) R := by
  let d : Rule A → ℝ := fun S => (doubles S.S).card
  have hd : ∀ S, S.valid X → 0 ≤ d S := fun _ _ => Nat.cast_nonneg _
  calc
    _ ≤ 5 * discount W X (nextMean W X (nextMean W X d)) R := by
      rw [discount_sum hw hs hr Finset.univ (fun u S => active W X S u),
        ← discount_factor]
      apply discount_mono hw hs hr
      intro S hS
      simpa only [d,nextMean,twoStep,Rule.next,ite_true,Bool.false_eq_true,
        ite_false,add_self_div_two] using active_total hw hs hS
    _ ≤ 20 * discount W X d R := by
      have h₁ := discount_nextMean_le hw hs hr (f := d) (hd R hr)
      have h₂ := discount_nextMean_le hw hs hr (f := nextMean W X d)
        (nextMean_nonnegative hw hs hr hd)
      linarith only [h₁,h₂]

/-- Exchange discounting with the initial choice of the seed set. -/
theorem startMean_discount (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (f : Rule A → ℝ) :
    startMean W X (fun _ S => discount W X f (firstRule S)) =
      ∑' j : ℕ, (1/2:ℝ)^j * startMean W X
        (fun _ S => later W X f j (firstRule S)) := by
  symm
  simp_rw [← startProb_sum W X]
  refine discount_finset_mean X.powerset (startProb W X)
    (fun j S => later W X f j (firstRule S))
    (fun S => discount W X f (firstRule S)) ?_
  intro S _ hS
  exact (discount_summable hw hs (startProb_first_valid hw hs ha hS) f).hasSum

/-- The stopping law includes one additional factor of one half. -/
theorem startMean_discount_doubles (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) :
    startMean W X (fun _ S =>
      discount W X (fun Q => (doubles Q.S).card) (firstRule S)) =
      2 * stopped W X := by
  rw [startMean_discount hw hs ha,stopped,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp_rw [later_config W X (fun T => (doubles T).card)]
  rw [pow_succ]
  ring

/-- Total discounted step activity after the initial seed choice,
in terms of the expected number of doublons at stopping. -/
theorem startMean_discount_active_total (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (ha : allowed X) :
    (∑ u : Defect A, startMean W X (fun _ S =>
      discount W X (fun Q => active W X Q u) (firstRule S))) ≤
      40 * stopped W X := by
  let d : Rule A → ℝ := fun Q => (doubles Q.S).card
  let b (u : Defect A) (S : Config A) :=
    discount W X (fun Q => active W X Q u) (firstRule S)
  calc
    _ = startMean W X (fun _ S => ∑ u : Defect A, b u S) := by
      simpa only [b,mul_one] using
        start_dot W X Finset.univ b (fun _ => 1)
    _ ≤ startMean W X (fun _ S => 20 * discount W X d (firstRule S)) := by
      apply start_rule_mono hw hs ha
      intro S hS
      exact discount_active_total hw hs hS
    _ = 20 * startMean W X (fun _ S => discount W X d (firstRule S)) := by
      simp_rw [← startProb_sum W X]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 40 * stopped W X := by
      unfold d
      rw [startMean_discount_doubles hw hs ha]
      ring

end Match

end FromZero
