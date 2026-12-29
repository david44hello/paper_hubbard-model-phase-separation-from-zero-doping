-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiniteColors
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L]

theorem four_average (f : V d L → ℝ) (hf : ∀ x, 0 ≤ f x) (x : V d L) :
    (∑ y : V d L, f (x - 4 • y)) ≤ (4:ℝ)^d.toNat * ∑ z, f z := by
  classical
  let Q := Fin d.toNat → Fin 4
  let carry : V d L → Q := fun y j =>
    ⟨4 * (y j).val / L, by
      apply (Nat.div_lt_iff_lt_mul (NeZero.pos L)).2
      have hv := ZMod.val_lt (y j)
      omega⟩
  let encode : V d L → V d L × Q := fun y => (x - 4 • y, carry y)
  have hinj : Function.Injective encode := by
    intro a b hab
    have he : x - 4 • a = x - 4 • b := congrArg Prod.fst hab
    have hs : (4 : ℕ) • a = 4 • b := by
      calc
        4 • a = x - (x - 4 • a) := by abel
        _ = x - (x - 4 • b) := by rw [he]
        _ = 4 • b := by abel
    funext j
    have hq : 4 * (a j).val / L = 4 * (b j).val / L :=
      congrArg (fun p : V d L × Q => (p.2 j).val) hab
    have hc :
        ((4 * (a j).val : ℕ) : ZMod L) =
          ((4 * (b j).val : ℕ) : ZMod L) := by
      simpa [nsmul_eq_mul] using congrFun hs j
    have hr := congrArg (fun t : ZMod L => t.val) hc
    simp only [ZMod.val_natCast] at hr
    have hm : 4 * (a j).val = 4 * (b j).val := by
      calc
        4 * (a j).val =
            (4 * (a j).val) % L + L * (4 * (a j).val / L) :=
          (Nat.mod_add_div _ _).symm
        _ = (4 * (b j).val) % L + L * (4 * (b j).val / L) := by
          rw [hr, hq]
        _ = 4 * (b j).val := Nat.mod_add_div _ _
    have hv : (a j).val = (b j).val := by omega
    simpa using congrArg (fun n : ℕ => (n : ZMod L)) hv
  calc
    (∑ y : V d L, f (x - 4 • y)) =
        ∑ p ∈ Finset.univ.image encode, f p.1 := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hinj hab
    _ ≤ ∑ p : V d L × Q, f p.1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p hp hnot
      exact hf p.1
    _ = ∑ z : V d L, (4 : ℝ) ^ d.toNat * f z := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z hz
      simp [Q, nsmul_eq_mul]
    _ = (4 : ℝ) ^ d.toNat * ∑ z, f z := by
      rw [Finset.mul_sum]

end FromZero
