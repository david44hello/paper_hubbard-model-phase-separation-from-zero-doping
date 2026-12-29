-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Price
public import FromZero.Prescribed
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace ChainRate

/-- The radicand in `Layout.steep`, with the actual rounded base side
and the current side supplied independently of the layout. The first
dyadic factor has exponent `i+1`, as in `ExactHubbard.Tree`. -/
def steepSq (d : Dim) (b c s : ℝ) (i : ℕ) (ℓ : ℝ) :=
  c * (1/2:ℝ)^(i+1) * Layout.gap b i * ℓ^(2*d.toNat-1) * s^2

/-- The common loss per hole, including the base-dependent prefactor.
The constant K is fixed before the base width and the depth are chosen. -/
def a (d : Dim) (K : ℝ) : Rate :=
  fun b c s i ℓ =>
    K * Real.exp (K * Real.sqrt s) *
      (steepSq d b c s i ℓ / ℓ^d.toNat) *
      (Real.pi/2 * Real.exp
        (-Real.sqrt (steepSq d b c s i ℓ) * Layout.gap b i / 12))^2

variable {K b c s ℓ : ℝ} {i : ℕ}

lemma steepSq_nonneg (d : Dim) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (s : ℝ) (i : ℕ) (hℓ : 0 ≤ ℓ) :
    0 ≤ steepSq d b c s i ℓ := by
  unfold steepSq Layout.gap
  positivity

lemma a_nonneg (d : Dim) (hK : 0 ≤ K) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (s : ℝ) (i : ℕ) (hℓ : 0 ≤ ℓ) :
    0 ≤ a d K b c s i ℓ := by
  have hq := steepSq_nonneg d hb hc s i hℓ
  unfold a
  positivity

/-- Three consequences of the lower growth condition. The factor 16
compensates for all four dyadic factors in the squared exponent. -/
lemma side_bounds (hs : 16 ≤ s) (hℓ : s^(10^i : ℕ) ≤ ℓ) :
    s ≤ ℓ ∧ (16:ℝ)^i ≤ ℓ ∧ (2:ℝ)^(i+1) ≤ ℓ := by
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hs₂ : 2 ≤ s := by linarith only [hs]
  have h₂ : i < (2:ℕ)^i := Nat.lt_two_pow_self
  have h₁₀ : i+1 ≤ (10:ℕ)^i :=
    (Nat.succ_le_of_lt h₂).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 10) i)
  have hp : s^(i+1) ≤ ℓ := (pow_le_pow_right₀ hs₁ h₁₀).trans hℓ
  have hbase : s ≤ s^(i+1) := le_self_pow₀ hs₁ (by omega)
  have hi : (16:ℝ)^i ≤ s^i := pow_le_pow_left₀ (by norm_num) hs i
  exact ⟨hbase.trans hp,
    hi.trans ((pow_le_pow_right₀ hs₁ (Nat.le_succ i)).trans hp),
    (pow_le_pow_left₀ (by norm_num) hs₂ (i+1)).trans hp⟩

/-- Exact separation of the base, level and side factors in the
square of the product of the steepness and the gap. -/
lemma steepSq_gap_sq (d : Dim) (b c s : ℝ) (i : ℕ) (ℓ : ℝ) :
    steepSq d b c s i ℓ * Layout.gap b i ^ 2 =
      c / 2 * (b/8)^3 * s^2 *
        ((1/16:ℝ)^i * ℓ^(2*d.toNat-1)) := by
  have hp : (1/16:ℝ)^i = ((1/2:ℝ)^i)^4 := by
    rw [← pow_mul, Nat.mul_comm i 4, pow_mul,
      show (1/2:ℝ)^4 = 1/16 by norm_num]
  unfold steepSq Layout.gap
  rw [hp, pow_add (1/2:ℝ) i 3, pow_succ (1/2:ℝ) i]
  ring

/-- In both dimensions the side exponent in `steepSq` is at least
three. One power of the side absorbs the dyadic loss, leaving a
linear lower bound on the product of the steepness and the gap.
Its coefficient can be made arbitrarily large at the base level. -/
theorem steep_gap_lower (d : Dim) (hb : 0 < b) (hc : 0 < c) (R : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∀ i : ℕ, ∀ ℓ ≥ s^(10^i : ℕ),
      R * ℓ ≤ Real.sqrt (steepSq d b c s i ℓ) * Layout.gap b i := by
  let A := c / 2 * (b/8)^3
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop (16:ℝ),
    eventually_ge_atTop (R^2/A)] with s hs hs'
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hR : R^2 ≤ A * s^2 := by
    rw [mul_comm A]
    exact (div_le_iff₀ hA).mp (hs'.trans (le_self_pow₀ hs₁ (by decide)))
  intro i ℓ hℓ
  obtain ⟨hsℓ,h₁₆,_⟩ := side_bounds hs hℓ
  have hℓ₁ := hs₁.trans hsℓ
  have hℓ₀ := zero_le_one.trans hℓ₁
  have hg : 0 ≤ Layout.gap b i := by unfold Layout.gap; positivity
  have hq := steepSq_nonneg d hb.le hc.le s i hℓ₀
  have hp : ℓ^2 ≤ (1/16:ℝ)^i * ℓ^(2*d.toNat-1) := by
    rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    calc
      ℓ^2 * 16^i ≤ ℓ^2 * ℓ :=
        mul_le_mul_of_nonneg_left h₁₆ (sq_nonneg _)
      _ = ℓ^3 := (pow_succ ℓ 2).symm
      _ ≤ ℓ^(2*d.toNat-1) :=
        pow_le_pow_right₀ hℓ₁ (by cases d <;> decide)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hg)
  rw [mul_pow, mul_pow, Real.sq_sqrt hq, steepSq_gap_sq]
  exact mul_le_mul hR hp (sq_nonneg _) ((sq_nonneg _).trans hR)

/-- Polynomial upper bound on the normalized squared steepness.
No upper bound on either positive angle parameter is needed. -/
lemma steepSq_div_le (d : Dim) (hb : 0 < b) (hc : 0 < c)
    (hs : 0 < s) (hsℓ : s ≤ ℓ) (i : ℕ) :
    steepSq d b c s i ℓ / ℓ^d.toNat ≤ c*b * ℓ^(d.toNat+1) := by
  have hℓ := hs.trans_le hsℓ
  have hg : 0 ≤ Layout.gap b i := by unfold Layout.gap; positivity
  have hgb : Layout.gap b i ≤ b := by
    unfold Layout.gap
    exact mul_le_of_le_one_left hb.le
      (pow_le_one₀ (by norm_num) (by norm_num))
  have hc' : c * (1/2:ℝ)^(i+1) ≤ c :=
    mul_le_of_le_one_right hc.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hcoef := mul_le_mul hc' hgb hg hc.le
  rw [div_le_iff₀ (pow_pos hℓ _)]
  unfold steepSq
  calc
    _ ≤ c*b * ℓ^(2*d.toNat-1) * ℓ^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hℓ.le _))
        (pow_le_pow_left₀ hs.le hsℓ 2) (sq_nonneg _) (by positivity)
    _ = c*b * ℓ^(d.toNat+1) * ℓ^d.toNat := by
      cases d <;> norm_num [Dim.toNat]
      ring

/-- Exponential decay with a fixed polynomial prefactor. -/
lemma exp_mul_pow_small (C : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, C * Real.exp (-x) * x^n ≤ δ := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (n : ℝ) 1 zero_lt_one).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with x hx
  change C * (x ^ (n : ℝ) * Real.exp (-1 * x)) < δ at hx
  rw [Real.rpow_natCast, neg_one_mul] at hx
  rw [mul_assoc, mul_comm (Real.exp _) (x^n)]
  exact hx.le

private lemma combine_exp (K u p x y : ℝ) :
    K * Real.exp u * p * (Real.pi/2 * Real.exp (-x * y / 12))^2 =
      K * (Real.pi/2)^2 * p * Real.exp (u - x*y/6) := by
  rw [show u - x*y/6 = u + (-x*y/12 + -x*y/12) by ring,
    Real.exp_add, Real.exp_add]
  ring

/-- A single exponential envelope works for every level and for every
base width above the threshold. The squared noise absorbs both the
factor `exp (K * sqrt s)` and the whole polynomial prefactor. -/
theorem exp_bound (d : Dim) (hK : 0 ≤ K) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ s ≥ S, ∀ i : ℕ, ∀ ℓ ≥ s^(10^i : ℕ),
      a d K b c s i ℓ ≤ Real.exp (-ℓ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (exp_mul_pow_small (K * (Real.pi/2)^2 * (c*b)) (d.toNat+1) zero_lt_one)
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (steep_gap_lower d hb hc (6*(K+2)))
  filter_upwards [eventually_ge_atTop (16:ℝ), eventually_ge_atTop T,
    eventually_ge_atTop B] with S hS hST hSB
  intro s hs i ℓ hℓ
  have hs₁ : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 16).trans (hS.trans hs)
  have hs₀ := zero_lt_one.trans_le hs₁
  have hsℓ := (side_bounds (hS.trans hs) hℓ).1
  have hℓ₀ := hs₀.trans_le hsℓ
  have hroot : Real.sqrt s ≤ s :=
    Real.sqrt_le_iff.mpr ⟨hs₀.le,le_self_pow₀ hs₁ (by decide)⟩
  have hgap := hB s (hSB.trans hs) i ℓ hℓ
  have he : Real.exp (K * Real.sqrt s -
      Real.sqrt (steepSq d b c s i ℓ) * Layout.gap b i / 6) ≤
      Real.exp (-ℓ) * Real.exp (-ℓ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hgap,mul_le_mul_of_nonneg_left (hroot.trans hsℓ) hK]
  have hp := steepSq_div_le d hb hc hs₀ hsℓ i
  unfold a
  rw [combine_exp]
  calc
    _ ≤ K * (Real.pi/2)^2 * (c*b * ℓ^(d.toNat+1)) *
        (Real.exp (-ℓ) * Real.exp (-ℓ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity))
        he (Real.exp_pos _).le (by positivity)
    _ = (K * (Real.pi/2)^2 * (c*b) * Real.exp (-ℓ) * ℓ^(d.toNat+1)) *
        Real.exp (-ℓ) := by ring
    _ ≤ Real.exp (-ℓ) :=
      mul_le_of_le_one_left (Real.exp_pos _).le
        (hT ℓ (hST.trans (hs.trans hsℓ)))

/-- The rapid loss required in `ProductGrid.Chain`. For each polynomial
degree and tolerance, the depth threshold is independent of the actual
rounded base width in the prescribed interval. -/
theorem uniformFast (d : Dim) (hK : 0 ≤ K) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, UniformFast S (a d K b c) := by
  filter_upwards [eventually_ge_atTop (16:ℝ),
    exp_bound d hK hb hc] with S hS he
  constructor
  · intro s hs i ℓ hℓ
    have hs₀ : 0 ≤ s := (by norm_num : (0:ℝ) ≤ 16).trans (hS.trans hs.1)
    exact a_nonneg d hK hb.le hc.le s i ((pow_nonneg hs₀ _).trans hℓ)
  intro n δ hδ
  obtain ⟨T,hT⟩ := eventually_atTop.mp (exp_mul_pow_small 1 n hδ)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 16)).eventually_ge_atTop T] with i hi
  intro s hs ℓ hℓ
  have h₁₆ := (side_bounds (hS.trans hs.1) hℓ).2.1
  have hℓ₀ : 0 ≤ ℓ := (by positivity : 0 ≤ (16:ℝ)^i).trans h₁₆
  have ht := hT ℓ (hi.trans h₁₆)
  rw [one_mul] at ht
  exact (mul_le_mul_of_nonneg_right (he s hs.1 i ℓ hℓ)
    (pow_nonneg hℓ₀ n)).trans ht

section LayoutBounds

variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ}

/-- The loss expressed entirely in the quantities of the layout. -/
def levelLoss (K : ℝ) (G : Layout d L) (U b c : ℝ) (i : ℕ) :=
  K * Real.exp (K * Real.sqrt (G.scale U 0)) *
    (G.steep U b c i ^ 2 / G.scale U i ^ d.toNat) *
    G.noise U b c i ^ 2

/-- Iterate the lower half of the growth rule through any available
level, including the terminal level. -/
lemma scale_ge_pow (G : Layout d L) (hs : 0 ≤ G.scale U 0)
    (hg : G.growth U) (hi : i ≤ G.k) :
    G.scale U 0 ^ (10^i : ℕ) ≤ G.scale U i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < G.k := hi
    rw [pow_succ (10:ℕ) i, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hs _) (ih hi'.le) 10).trans
      (hg i hi').1

/-- Exact agreement with the squared steepness and noise at level i. -/
lemma at_scale (G : Layout d L) (K : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 ≤ G.scale U 0) (hg : G.growth U) (hi : i ≤ G.k) :
    a d K b c (G.scale U 0) i (G.scale U i) =
      levelLoss K G U b c i := by
  have hℓ : 0 ≤ G.scale U i :=
    (pow_nonneg hs _).trans (scale_ge_pow G hs hg hi)
  have hq := steepSq_nonneg d hb hc (G.scale U 0) i hℓ
  unfold a levelLoss Layout.noise Layout.steep
  unfold steepSq at hq ⊢
  rw [Real.sq_sqrt hq]

/-- The scalar supplied to both conclusions of `ChainBound` is exactly
the last-level noise loss. -/
theorem errorAt_eq (G : Layout d L) (K : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 ≤ G.scale U 0) (hg : G.growth U) :
    errorAt (a d K) G U b c = levelLoss K G U b c G.k :=
  at_scale G K hb hc hs hg le_rfl

end LayoutBounds

/-- Uniform last-level decay on growing layouts. The minimum depth
precedes the choice of the repulsion, torus and layout. -/
theorem top_decay (d : Dim) (hK : 0 ≤ K) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ n : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ k₀ : ℕ, ∀ (U : ℝ) (L : ℕ) [NeZero L] (G : Layout d L),
        G.growth U → G.scale U 0 ∈ Set.Icc S (S+1) → k₀ ≤ G.k →
        0 ≤ levelLoss K G U b c G.k ∧
          levelLoss K G U b c G.k * G.scale U G.k ^ n ≤ δ := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    uniformFast d hK hb hc] with S hS hf
  intro n δ hδ
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (hf.2 n δ hδ)
  refine ⟨k₀,?_⟩
  intro U L inst G hg hs hk
  have hs₀ := hS.trans hs.1
  have hℓ := scale_ge_pow G hs₀ hg (le_refl G.k)
  rw [← errorAt_eq G K hb.le hc.le hs₀ hg]
  unfold errorAt
  exact ⟨hf.1 _ hs G.k _ hℓ,hk₀ G.k hk _ hs _ hℓ⟩

/-- Below the terminal level the upper half of the growth rule allows
any fixed power of the next side. An extra power of the current side
gives a summable dyadic majorant, uniformly in the total depth. -/
theorem next_scale_decay (d : Dim) (hK : 0 ≤ K) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop, ∀ (U : ℝ) (L : ℕ) [NeZero L] (G : Layout d L),
      S ≤ G.scale U 0 → G.growth U → ∀ i < G.k,
        levelLoss K G U b c i * G.scale U (i+1)^n ≤
          δ * (1/2:ℝ)^(i+1) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (exp_mul_pow_small 1 (100*n+1) hδ)
  filter_upwards [eventually_ge_atTop (16:ℝ), eventually_ge_atTop T,
    exp_bound d hK hb hc] with S hS hST he
  intro U L inst G hs hg i hi
  have hs₁₆ := hS.trans hs
  have hs₀ : 0 ≤ G.scale U 0 :=
    (by norm_num : (0:ℝ) ≤ 16).trans hs₁₆
  have hlow := scale_ge_pow G hs₀ hg hi.le
  obtain ⟨hsℓ,_,h₂⟩ := side_bounds hs₁₆ hlow
  have hℓ₀ := hs₀.trans hsℓ
  have hnext : 0 ≤ G.scale U (i+1) :=
    (pow_nonneg hs₀ _).trans
      (scale_ge_pow G hs₀ hg (Nat.succ_le_of_lt hi))
  have ha : levelLoss K G U b c i ≤ Real.exp (-G.scale U i) := by
    rw [← at_scale G K hb.le hc.le hs₀ hg hi.le]
    exact he _ hs i _ hlow
  have ht := hT (G.scale U i) (hST.trans (hs.trans hsℓ))
  rw [one_mul, pow_succ (G.scale U i) (100*n),
    ← mul_assoc, pow_mul (G.scale U i) 100 n] at ht
  rw [one_div_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ ≤ Real.exp (-G.scale U i) * (G.scale U i ^ 100)^n * G.scale U i :=
      mul_le_mul
        (mul_le_mul ha (pow_le_pow_left₀ hnext (hg i hi).2 n)
          (pow_nonneg hnext n) (Real.exp_pos _).le)
        h₂ (by positivity) (by positivity)
    _ ≤ δ := ht

/-- It remains to establish the two finite-layout inequalities with
the explicit terminal loss. The analytic rate and its uniformity in
the rounded base width then supply the rest of `ProductGrid.Chain`. -/
theorem chain_of_levelLoss {d : Dim} {D : Setup} {lim : ℝ → ℝ}
    (hK : 0 ≤ K)
    (hlim : ∀ c₄ : ℝ, 0 < c₄ → lim c₄ ∈ Set.Ioc (0:ℝ) 1)
    (hbound : ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M →
      ∀ c₄ : ℝ, 0 < c₄ → ∀ c₅ ∈ Set.Ioc (0:ℝ) (lim c₄),
      ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
        ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
        ∀ G : Layout d L, rangeOf G M G.k U S → Prescribed G →
          ChainBound G Z U (D.C/U) b c₄ c₅ (levelLoss K G U b c₅ G.k)) :
    ProductGrid.Chain d D (a d K) lim := by
  refine ⟨hlim,fun b hb M hM c₄ h₄ c₅ h₅ => ?_⟩
  filter_upwards [uniformFast d hK hb.1 h₅.1,
    hbound b hb M hM c₄ h₄ c₅ h₅] with S hf hS
  refine ⟨hf,?_⟩
  filter_upwards [hS] with U hu
  intro L inst Z hZ G hG hp
  have hs : 0 ≤ G.scale U 0 := zero_le_one.trans hG.1.2.2.2.1
  rw [errorAt_eq G K hb.1.le h₅.1.le hs hG.1.2.1]
  exact hu L Z hZ G hG hp

end ChainRate

end FromZero
