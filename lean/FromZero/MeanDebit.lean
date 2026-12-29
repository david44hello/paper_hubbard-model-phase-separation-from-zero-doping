-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafDebits
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}

/-- The full label has squared amplitude `cos² α`. All remaining
labels together have squared amplitude `sin² α` at every level. -/
private lemma sum_nonfull_weights_sq (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (U b c : ℝ) (X : Occupation d L) :
    (∑ m ∈ labels j, (weights G U b c j x m X)^2 * ind (m ≠ .full)) =
      Real.sin (mainAngle G U b c j x X)^2 := by
  let p (m : Mark) := (weights G U b c j x m X)^2
  let α := mainAngle G U b c j x X
  have hn : (∑ m ∈ labels j, p m) = 1 := norm_weights hj hx U b c X
  have hfull : Mark.full ∈ labels j := by simp [labels,permitted]
  have hc : (∑ m ∈ labels j, if m = .full then p m else 0) =
      Real.cos α ^ 2 := by
    rw [Finset.sum_eq_single_of_mem Mark.full hfull]
    · simp [p,weights,Labels.factor,α,mainAngle]
    · intro m _ hm
      simp [hm]
  calc
    _ = ∑ m ∈ labels j, (p m - if m = .full then p m else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m = .full <;> simp [p,ind,hm]
    _ = 1 - Real.cos α ^ 2 := by
      rw [Finset.sum_sub_distrib,hn,hc]
    _ = _ := sub_eq_iff_eq_add.mpr (Real.sin_sq_add_cos_sq α).symm

/-- Proposition 5.3. Averaging the debit over the permitted labels
gives the response weight on the main bill and the incoming nonfull
mass on the fine bill at level zero. -/
theorem sum_debit (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (U b c ε A B F : ℝ) (X : Occupation d L) :
    (∑ m ∈ labels j, (weights G U b c j x m X)^2 * debit G U b c ε A B F j x m X) =
      meanDebit G U b c ε A B F j x X := by
  let p (m : Mark) := (weights G U b c j x m X)^2
  let α := mainAngle G U b c j x X
  let T := if j = 0 then fineBill G U ε F j x X else 0
  have hn : (∑ m ∈ labels j, p m) = 1 := norm_weights hj hx U b c X
  have hs : (∑ m ∈ labels j, p m * ind (m ≠ .full)) = Real.sin α ^ 2 :=
    sum_nonfull_weights_sq hj hx U b c X
  have hnone : Mark.none ∉ labels j := by
    intro hm
    have hp : permitted j .none := (Finset.mem_filter.mp hm).2
    exact not_none hp rfl
  have hseed : (∑ m ∈ labels j, p m * seedNodeWeight G U b c j m) =
      responseWeight G U b c j x X := by
    let R := G.steep U b c j ^ 2 / G.scale U j ^ (2*d.toNat)
    let N₂ := G.noise U b c j ^ 2
    change _ = R * (Real.sin α ^ 2 + N₂)
    rw [← hs,← one_mul N₂,← hn,Finset.sum_mul,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_add]
    exact mul_left_comm (p m) R (ind (m ≠ .full) + N₂)
  calc
    _ = (∑ m ∈ labels j, p m * seedNodeWeight G U b c j m) *
          mainBill G U ε A B j x X +
        (∑ m ∈ labels j, p m * ind (m ≠ .full)) * T := by
      rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≠ .none := fun he => hnone (he ▸ hm)
      have hf : (if j = 0 ∧ m ≠ .full then fineBill G U ε F j x X else 0) =
          ind (m ≠ .full) * T := by
        by_cases he : m = .full <;> simp [ind,he,T]
      rw [debit,ite_eq_right hm',hf,mul_add]
      simp only [p,mul_assoc]
    _ = _ := by
      rw [hseed,hs,meanDebit]
      by_cases hj₀ : j = 0 <;> simp [T,hj₀,α]

/-- Summing the debit averaged in each outcome vector gives the
mean debit averaged in the incoming vector. -/
theorem debit_price (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (U b c ε A B F : ℝ) (ψ : Vec d L) :
    (∑ m ∈ labels j, avg (d := d) (outcome G U b c j x m ψ) (debit G U b c ε A B F j x m)) =
      avg (d := d) ψ (meanDebit G U b c ε A B F j x) := by
  unfold avg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← sum_debit hj hx U b c ε A B F X,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ‖(weights G U b c j x m X : ℂ) * ψ X‖^2 *
    debit G U b c ε A B F j x m X = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]
  exact mul_left_comm _ _ _

end FromZero.Record
