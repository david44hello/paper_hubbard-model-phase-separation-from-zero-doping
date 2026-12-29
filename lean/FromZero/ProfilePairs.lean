-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ShellMass
public import FromZero.SurfaceProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

/-- A multiplicity bound and a covered mass bound, each of order r^n,
give a summable profile of order 2*n+2 on the set of pairs. -/
theorem pair_shell {A B : Type} {S : Finset A} {T : Finset B} {q n : ℕ}
    (hq : 0 < q) (m : A → B → ℕ) (p : B → ℝ) (hp : ∀ x, 0 ≤ p x)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hm : ∀ r : ℕ, 1 ≤ r → ∀ x ∈ T,
      ((S.filter fun a => m a x ≤ r*q).card:ℝ) ≤ K * (r:ℝ)^n)
    (hv : ∀ r : ℕ, 1 ≤ r →
      ∑ x ∈ T.filter (fun x => ∃ a ∈ S, m a x ≤ r*q), p x ≤ C * (r:ℝ)^n) :
    ∑ a ∈ S, ∑ x ∈ T, ((1 + (m a x:ℝ)/q)^(2*n+2))⁻¹ * p x ≤ 2*(K*C) := by
  have hvol (r : ℕ) (hr : 1 ≤ r) :
      ∑ z ∈ (S ×ˢ T).filter (fun z => m z.1 z.2 ≤ r*q), p z.2 ≤
        (K*C) * (r:ℝ)^(2*n) := by
    rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
    calc
      _ ≤ (K * (r:ℝ)^n) *
          ∑ x ∈ T.filter (fun x => ∃ a ∈ S, m a x ≤ r*q), p x := by
        rw [Finset.sum_filter,Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        change (∑ a ∈ S, if m a x ≤ r*q then p x else 0) ≤ _
        by_cases he : ∃ a ∈ S, m a x ≤ r*q
        · rw [ite_eq_left he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hm r hr x hx) (hp x)
        rw [ite_eq_right he,mul_zero]
        exact le_of_eq (Finset.sum_eq_zero fun a ha =>
          ite_eq_right (fun h => he ⟨a,ha,h⟩))
      _ ≤ (K * (r:ℝ)^n) * (C * (r:ℝ)^n) :=
        mul_le_mul_of_nonneg_left (hv r hr) (by positivity)
      _ = _ := by rw [two_mul n,pow_add,mul_mul_mul_comm]
  have h := shell_mass (S := S ×ˢ T) (n := 2*n) hq (mul_nonneg hK hC)
    (fun z => m z.1 z.2) (fun z => p z.2) (fun z _ => hp z.2) hvol
  rw [Finset.sum_product] at h
  exact h

end FromZero.Contours
