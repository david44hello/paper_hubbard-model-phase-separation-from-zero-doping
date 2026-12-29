-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourVolume
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {ι : Type} {S : Finset ι} {q n : ℕ} {C : ℝ}

lemma reciprocal_sq_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i:ℝ)+1)⁻¹ ^ 2) ≤ 2 - 2/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    have hN := Nat.cast_nonneg (α := ℝ) N
    field_simp
    linarith

lemma shell_cost (hq : 0 < q) (m i : ℕ) (h : m / q = i) (n : ℕ) :
    ((1 + (m : ℝ)/q)^(n+2))⁻¹ ≤ (((i:ℝ)+1)^(n+2))⁻¹ := by
  have h₁ : (i : ℝ) ≤ (m:ℝ)/q := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < q)]
    exact_mod_cast (show i*q ≤ m by rw [← h]; exact Nat.div_mul_le_self _ _)
  rw [← one_div,← one_div (((i:ℝ)+1)^(n+2))]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h₁]) _

/-- A radius-r mass bound of order r^n implies an integrable
bound on the profile of order n+2. Radii are measured in units q. -/
theorem shell_mass (hq : 0 < q) (hC : 0 ≤ C) (m : ι → ℕ) (p : ι → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x)
    (hvol : ∀ r : ℕ, 1 ≤ r →
      ∑ x ∈ S.filter (fun x => m x ≤ r*q), p x ≤ C * (r:ℝ)^n) :
    ∑ x ∈ S, ((1 + (m x:ℝ)/q)^(n+2))⁻¹ * p x ≤ 2*C := by
  let N := S.sup (fun x => m x / q) + 1
  have hm (x : ι) (hx : x ∈ S) : m x / q ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun y => m y / q) hx))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ Finset.range N, C * (((i:ℝ)+1)⁻¹ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let B := S.filter (fun x => m x / q = i)
      have hsub : B ⊆ S.filter (fun x => m x ≤ (i+1)*q) := by
        intro x hx
        obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hs,((Nat.div_lt_iff_lt_mul hq).mp
          (by rw [hi]; exact Nat.lt_succ_self i)).le⟩
      have hB : ∑ x ∈ B, p x ≤ C * ((i:ℝ)+1)^n := by
        have h := hvol (i+1) (by omega)
        rw [Nat.cast_add,Nat.cast_one] at h
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun x hx _ => hp x (Finset.mem_filter.mp hx).1)).trans h
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hB
        (by positivity : 0 ≤ (((i:ℝ)+1)^(n+2))⁻¹)).trans_eq ?_)
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hx
        exact mul_le_mul_of_nonneg_right (shell_cost hq _ _ hi n) (hp x hs)
      rw [pow_add]
      field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left ((reciprocal_sq_sum N).trans
        (sub_le_self _ (by positivity))) hC

end FromZero.Contours
