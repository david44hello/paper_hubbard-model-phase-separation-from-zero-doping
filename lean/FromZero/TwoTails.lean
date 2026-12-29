-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Threshold
public import FromZero.Circuit
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {ι : Type} [Fintype ι]

def loss (x y : Fiber ι) (a b n : ι → ℝ) (s δ : ℝ) :=
  countMean x a b / s + 2 * (δ / s) + countMean y b n / s

lemma mean_comm (x : Fiber ι) (a b : ι → ℝ) :
    countMean x a b = countMean x b a := by
  unfold countMean
  simp_rw [abs_sub_comm (a _) (b _)]

theorem threshold_shift (A : Fiber ι →L[ℂ] Fiber ι) (a b n : ι → ℝ) {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 ≤ δ) (ha : ∀ x, ‖A x‖ ≤ ‖x‖)
    (hc : ∀ x, ‖A (diagOp b x) - diagOp b (A x)‖ ≤ δ * ‖x‖)
    (x : Fiber ι) (hx : ‖x‖ = 1) (r : ℝ) :
    above (A x) a r ≤ above x n (r-3*s) + loss (A x) x a b n s δ := by
  rw [show r-3*s = r-s-s-s by ring,loss]
  linarith only [above_widen (A x) a b (r := r) hs,
    above_transfer A b hs hδ ha hc x hx (r-s), above_widen x b n (r := r-s-s) hs]

theorem both_shifts (Y : Fiber ι ≃ₗᵢ[ℂ] Fiber ι) (a b n : ι → ℝ) {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 ≤ δ)
    (hc : ∀ x, ‖Y (diagOp b x) - diagOp b (Y x)‖ ≤ δ * ‖x‖)
    (x : Fiber ι) (hx : ‖x‖ = 1) (r : ℝ) :
    above x a r ≤ above (Y x) n (r-3*s) + loss x (Y x) a b n s δ ∧
    above (Y x) n r ≤ above x a (r-3*s) + loss x (Y x) a b n s δ := by
  have hi (y : Fiber ι) :
      ‖Y.symm (diagOp b y) - diagOp b (Y.symm y)‖ ≤ δ * ‖y‖ := by
    have h := hc (Y.symm y)
    rw [Y.apply_symm_apply,Y.symm.norm_map] at h
    rw [← Y.norm_map, map_sub, Y.apply_symm_apply, norm_sub_rev]
    exact h
  constructor
  · have h := threshold_shift Y.symm.toContinuousLinearEquiv.toContinuousLinearMap
      a b n hs hδ (fun y => (Y.symm.norm_map y).le) hi (Y x) ((Y.norm_map x).trans hx) r
    change above (Y.symm (Y x)) _ _ ≤ _ + loss (Y.symm (Y x)) _ _ _ _ _ _ at h
    rwa [Y.symm_apply_apply] at h
  · have h := threshold_shift Y.toContinuousLinearEquiv.toContinuousLinearMap
      n b a hs hδ (fun y => (Y.norm_map y).le) hc x hx r
    change above (Y x) _ _ ≤ _ + loss (Y x) _ _ _ _ _ _ at h
    rw [loss, mean_comm (Y x) n, mean_comm x b] at h
    rw [loss]
    linarith only [h]

lemma above_mono (x : Fiber ι) (a : ι → ℝ) {r t : ℝ} (h : r ≤ t) :
    above x a t ≤ above x a r := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with ht hr hr
  · exact le_rfl
  · exact (hr (h.trans ht)).elim
  · exact sq_nonneg _
  · exact le_rfl

lemma above_zero (x : Fiber ι) (hx : ‖x‖ = 1) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    above x a 0 = 1 := by
  simp only [above,ha,ite_true,← PiLp.norm_sq_eq_of_L2,hx,one_pow]

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

lemma bad_subtract (x : Vec d L) (hx : ‖x‖ = 1) (q : ℕ) (z : V d L)
    {ν ε m s t : ℝ} (hs : 0 < s) (he : 4*s ≤ ε*m) (ht : (1-ν)*m < t) (hl : 4*s ≤ t) :
    let a := missing (d := d) (cube q z)
    test (d := d) (pureOp x) (bad ν ε m) q z ≤
      1 - above x a (0-3*s) + above x a (4*s) - above x a t := by
  dsimp only
  have h1 : 1 = ∑ i, ‖x i‖ ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2,hx,one_pow]
  unfold test above
  rw [h1,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [pure_prob]
  let r := missing (d := d) (cube q z) X
  change (if bad ν ε m r then _ else _) ≤ ‖x X‖^2 - (if 0-3*s ≤ r then _ else _) +
    (if 4*s ≤ r then _ else _) - (if t ≤ r then _ else _)
  have hp := sq_nonneg ‖x X‖
  by_cases hb : bad ν ε m r
  · rw [ite_eq_left hb]
    rcases hb with h|⟨h,h'⟩
    · rw [ite_eq_right (show ¬0-3*s ≤ r by linarith),ite_eq_right (show ¬4*s ≤ r by linarith),
        ite_eq_right (show ¬t ≤ r by linarith)]
      simp
    · rw [ite_eq_left (show 0-3*s ≤ r by linarith),ite_eq_left (he.trans h),ite_eq_right (not_le.mpr (h'.trans_lt ht))]
      linarith
  · rw [ite_eq_right hb]
    split_ifs <;> linarith

/-- Three changes of threshold control both the negative and the intermediate
charge events. The same estimate retains the coefficient of the rich probability. -/
theorem cube_transfer (Y : RotationAt d L) (x : Vec d L) (hx : ‖x‖ = 1)
    (q : ℕ) (z : V d L) (b n : Occupation d L → ℝ) (hn : ∀ i, 0 ≤ n i)
    {ν ε m s H δ : ℝ} (hs : 0 < s) (he : 4*s ≤ ε*m) (ht : (1-ν)*m < H-3*s)
    (hl : 4*s ≤ H-3*s) (hδ : 0 ≤ δ)
    (hc : ∀ y, ‖Y (diagOp b y) - diagOp b (Y y)‖ ≤ δ * ‖y‖) :
    let a := missing (d := d) (cube q z)
    let e := loss x (Y x) a b n s δ
    test (d := d) (pureOp x) (bad ν ε m) q z ≤ above (Y x) n s - above (Y x) n H + 3*e ∧
    above (Y x) n H ≤ test (d := d) (pureOp x) (rich ν m) q z + e := by
  let a := missing (d := d) (cube q z)
  have h := both_shifts Y a b n hs hδ hc x hx
  have h₀ := (h 0).2
  rw [above_zero _ ((Y.norm_map x).trans hx) _ hn] at h₀
  have h₁ := (h (4*s)).1
  rw [show 4*s - 3*s = s by ring] at h₁
  have h₂ := (h H).2
  constructor
  · have h₃ := bad_subtract x hx q z hs he ht hl
    dsimp only [a] at *
    linarith only [h₀,h₁,h₂,h₃]
  · have heq : test (d := d) (pureOp x) (rich ν m) q z = above x a ((1-ν)*m) := by
      simp only [test,rich,pure_prob,above,a]
    rw [heq]
    exact h₂.trans (add_le_add (above_mono x a ht.le) le_rfl)

end FromZero
