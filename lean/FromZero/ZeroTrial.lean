-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerCost
public import ExactHubbard.PureCore
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}


variable {D₀ : Setup}

lemma projected_zero_short (hz : Z.good U C ε r) (hn : ‖ψ‖ = 1) (hψ : ψ ∈ sectorH d L 0)
    (hp : ψ ∈ projectedSpace (V d L)) :
    expect (total Z.short) ψ = 0 := by
  let f := pureState (d := d) ψ hn
  have he : ∑ x, count f x = 0 := by
    rw [zero_count hψ]
    simp [expect,D_projected hp]
  rw [← pure_avg hn,total,avg_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  have hS := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun x _ _ => count_nn f x)
  rw [he] at hS
  exact abs_nonpos_iff.mp ((short_avg hz f S).trans
    (mul_nonpos_of_nonneg_of_nonpos (onorm_nonneg _) hS))

lemma projected_zero_tail (hz : Z.good U C ε r) (hn : ‖ψ‖ = 1) :
    expect (total Z.tail) ψ ≤ ε * exchangeJ U * torusSites d L := by
  have h : weight 0 Z.tail ≤ ε * exchangeJ U := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    simpa only [zero_mul,Real.exp_zero,one_mul] using hz.2.2.2.2.2.2.2.2 x
  rw [← pure_avg hn,mul_comm _ (torusSites d L:ℝ)]
  exact (le_abs_self _).trans ((avg_abs _ _).trans (total_onorm hz.2.2.2.1.zero h le_rfl))

lemma zero_trial (ha : Applies D₀ U Z) :
    rawH d L U 0 ≤ torusF d L U 0 + D₀.C/U * exchangeJ U * torusSites d L := by
  obtain ⟨ψ,hψ,hn,hg⟩ := exists_groundVector (tJOp (torusGraph d.toNat L) (exchangeJ U))
    _ (projected_nonzero d L 0)
  have hd : expect (D d L) ψ = 0 := by simp [expect,D_projected hψ.1]
  have hv : expect ((ExactHubbard.Leaf.plain d L U).K U) ψ = torusF d L U 0 := by
    rw [Rotation.K_expect,hd,mul_zero,zero_add,expect,
      ExactHubbard.Leaf.plain_on_projected U hψ.1]
    exact hg
  have he : Z.ham U = (ExactHubbard.Leaf.plain d L U).K U + total Z.short + total Z.tail := by
    rw [Potential.ham,Rotation.K,ExactHubbard.Leaf.plain]
    dsimp only
    rw [Assemble.core_total]
    simp only [total,Pi.add_apply,Finset.sum_add_distrib]
    abel
  refine (positive_lower ha (Nat.zero_le _) hψ.2 hn).trans ?_
  rw [he,Spin.expect_add,Spin.expect_add,hv,projected_zero_short ha.2.2.1 hn hψ.2 hψ.1,add_zero]
  exact add_le_add le_rfl (projected_zero_tail ha.2.2.1 hn)

end FromZero.Patch
