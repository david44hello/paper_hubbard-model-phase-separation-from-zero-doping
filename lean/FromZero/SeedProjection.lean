-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedAllowance
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A} {X B : Config A}
    {π : Pairs A} {K b : ℝ} {m : A → ℝ} {p : A × A → ℝ}
    {z : A} {t : Bool} {F : Pairs A → Pairs A}

lemma seed_allowance_nonneg (hb : 0 ≤ b) (hm : ∀ x, 0 ≤ m x)
    (hp : ∀ v, 0 ≤ p v) {H : Defect A → ℝ} (hH : ∀ u, 0 ≤ H u) (X : Config A)
    (π : Pairs A) : 0 ≤ seedAllowance X π b m p H :=
  add_nonneg (add_nonneg hb (Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (hH _)))
    (Finset.sum_nonneg fun v _ => mul_nonneg (hp v) (add_nonneg (hH _) (hH _)))

lemma allowance_sum {ι : Type} (I : Finset ι) (f : ι → ℝ) (H : ι → Defect A → ℝ)
    (X : Config A) (π : Pairs A) (b : ℝ) (m : A → ℝ) (p : A × A → ℝ) :
    (∑ i ∈ I, f i * seedAllowance X π b m p (H i)) =
      seedAllowance X π ((∑ i ∈ I, f i)*b) m p (fun u => ∑ i ∈ I, f i * H i u) := by
  unfold seedAllowance
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := I) (t := marks X π)]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  congr 1
  · rw [Finset.sum_comm (s := I) (t := π)]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [Finset.sum_comm (s := I) (t := π)]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma allowance_le (hπ : Valid X π) (hd : Disjoint X B)
    {H G : Defect A → ℝ} {b' P : ℝ}
    (hm : ∀ x, 0 ≤ m x) (hp : ∀ v, 0 ≤ p v) (hb : b' ≤ P * b)
    (h : ∀ u ∉ B, H u ≤ P * G u) :
    seedAllowance X π b' m p H ≤ P * seedAllowance X π b m p G := by
  simp only [seedAllowance,mul_add,Finset.mul_sum]
  refine add_le_add (add_le_add hb (Finset.sum_le_sum fun x hx => ?_))
    (Finset.sum_le_sum fun v hv => ?_)
  · have hx' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    rw [mul_left_comm P]
    exact mul_le_mul_of_nonneg_left (h _ (Finset.disjoint_left.mp hd hx')) (hm _)
  have hx := (Finset.mem_filter.mp (hπ.2.1 (Finset.mem_image_of_mem Prod.fst hv))).2
  have hy : v.2 ∈ doubles X := hπ.1 ▸ Finset.mem_image_of_mem Prod.snd hv
  rw [mul_left_comm P,mul_left_comm P]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h _ (Finset.disjoint_left.mp hd hx)) (hp _))
    (mul_le_mul_of_nonneg_left (h _ (Finset.disjoint_left.mp hd (Finset.mem_filter.mp hy).2)) (hp _))

theorem allowance_projection (hF : Projection W X B t z K F)
    (hd : Disjoint X B) (hπ : π ∈ matchings X)
    (hb : 0 ≤ b) (hm : ∀ x, 0 ≤ m x) (hp : ∀ v, 0 ≤ p v) :
    (∑ τ ∈ fiber (X ∪ B) F π, massAt W (X ∪ B) t τ *
      seedAllowance X π b m p (hitAt B τ)) ≤
    K * massAt W X t π * seedAllowance X π b m p (fun u => penalty W u z X π) := by
  rw [allowance_sum]
  obtain ⟨h₁,h₂⟩ := hF.2.2 π hπ
  exact allowance_le (Finset.mem_filter.mp hπ).2 hd hm hp
    (mul_le_mul_of_nonneg_right h₁ hb) h₂

end FromZero.Match
