-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Spatial
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- The loss is additive on unit vectors. In particular a lower bound on
the probability of a rich cube keeps its leading coefficient. -/
theorem window_additive (A : Fiber ι →L[ℂ] Fiber ι) (a : ι → ℝ) {r s δ : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hδ : 0 ≤ δ)
    (ha : ∀ x, ‖A x‖ ≤ ‖x‖)
    (hc : ∀ x, ‖A (diagOp a x) - diagOp a (A x)‖ ≤ δ * ‖x‖)
    (x : Fiber ι) (hx : ‖x‖ = 1) :
    eventMass (A x) a r ≤ eventMass x a (r+s) + 2 * (δ/s) := by
  have h := (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right (leakage A a hr (lt_add_of_pos_right r hs) hδ hc)
      (norm_nonneg _))
  rw [hx,mul_one,add_sub_cancel_left] at h
  have hn := (trunc_le a r _).trans (ha (diagOp (withinWindow a (r+s)) x))
  have hb : ‖diagOp (withinWindow a r) (A x)‖ ≤
      ‖diagOp (withinWindow a (r+s)) x‖ + δ/s := by
    conv_lhs => rw [← trunc_split a (r+s) x,map_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add hn h)
  have hu := (trunc_le a r (A x)).trans ((ha x).trans_eq hx)
  have hv := (trunc_le a (r+s) x).trans_eq hx
  have ht : ‖diagOp (withinWindow a r) (A x)‖ + ‖diagOp (withinWindow a (r+s)) x‖ ≤
      2 := by linarith only [hu,hv]
  have hd := mul_le_mul (sub_le_iff_le_add'.mpr hb) ht
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (div_nonneg hδ hs.le)
  unfold eventMass
  rw [← window_mass,← window_mass]
  linarith only [hd]

def above (x : Fiber ι) (a : ι → ℝ) (r : ℝ) :=
  ∑ i, if r ≤ a i then ‖x i‖^2 else 0

lemma above_center (x : Fiber ι) (a : ι → ℝ) {r b : ℝ}
    (hr : r ≤ b) (h : ∀ i, a i ≤ b) :
    above x a r = eventMass x (fun i => a i - b) (b-r) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : |a i - b| ≤ b-r ↔ r ≤ a i := by
    rw [abs_le]
    constructor
    · intro hl
      linarith [hl.1]
    · intro hi
      constructor <;> linarith [h i]
  simp only [he]

lemma centered_comm (A : Fiber ι →L[ℂ] Fiber ι) (a : ι → ℝ) {δ : ℝ}
    (hc : ∀ x, ‖A (diagOp a x) - diagOp a (A x)‖ ≤ δ * ‖x‖)
    (b : ℝ) (x : Fiber ι) :
    ‖A (diagOp (fun i => a i - b) x) - diagOp (fun i => a i - b) (A x)‖ ≤ δ * ‖x‖ := by
  have he (y : Fiber ι) :
      diagOp (fun i => a i - b) y = diagOp a y - (b : ℂ) • y := by
    ext i
    simp [diag_apply,sub_mul]
  rw [he,he,map_sub,map_smul,sub_sub_sub_cancel_right]
  exact hc x

theorem above_transfer (A : Fiber ι →L[ℂ] Fiber ι) (a : ι → ℝ) {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 ≤ δ) (ha : ∀ x, ‖A x‖ ≤ ‖x‖)
    (hc : ∀ x, ‖A (diagOp a x) - diagOp a (A x)‖ ≤ δ * ‖x‖)
    (x : Fiber ι) (hx : ‖x‖ = 1) (r : ℝ) :
    above (A x) a r ≤ above x a (r-s) + 2 * (δ/s) := by
  obtain ⟨u,hu⟩ := (Set.finite_range a).bddAbove
  let b := max r u
  have hb : r ≤ b := le_max_left _ _
  have he (i : ι) : a i ≤ b := (hu (Set.mem_range_self i)).trans (le_max_right _ _)
  rw [above_center _ a hb he,above_center _ a (show r-s ≤ b by linarith) he,
    show b-(r-s) = b-r+s by ring]
  exact window_additive _ _ (sub_nonneg.mpr hb) hs hδ ha (centered_comm A a hc b) x hx

lemma above_widen (x : Fiber ι) (a b : ι → ℝ) {r s : ℝ} (hs : 0 < s) :
    above x a r ≤ above x b (r-s) + countMean x a b / s := by
  unfold above countMean
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hp := div_nonneg (mul_nonneg (sq_nonneg ‖x i‖) (abs_nonneg (a i - b i))) hs.le
  split_ifs with ha hb hb
  · exact le_add_of_nonneg_right hp
  · rw [zero_add,le_div_iff₀ hs]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (a i - b i)]) (sq_nonneg _)
  · exact add_nonneg (sq_nonneg _) hp
  · simpa using hp

end FromZero
