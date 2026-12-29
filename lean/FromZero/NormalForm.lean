-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Exchange
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit

/-- Remaining constructive part of the circuit. The short exchange term
and charge estimate will follow separately. T is a strictly local error. -/
def LayerLaw (d : Dim) :=
  ∃ B : ℝ, 0 < B ∧ ∃ depth s₀ : ℕ, 3 ≤ s₀ ∧ ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L →
      ∃ (Y : RotationAt d L) (A : ℕ → Family d L) (n : ℕ) (T : Family d L),
        n < depth ∧ (∀ j ≤ n, Layer (A j)) ∧
        (∀ j ≤ n, weight 1 (A j) ≤ B/U) ∧
        Y.toContinuousLinearEquiv.toContinuousLinearMap = unitaryProduct A n ∧
        (∀ k, ∀ ψ : Vec d L, Y ψ ∈ electronSector (V d L × Fin 2) k ↔
          ψ ∈ electronSector (V d L × Fin 2) k) ∧
        (∀ (t : V d L), fourShift (d := d) t → ∀ u, Spin.shiftSigns (d := d) t u →
          ∀ ψ, Y (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
            Spin.pull (Spin.shiftO (d := d) t) u (Y ψ)) ∧
        Local T ∧ Hermitian T ∧ periodic T ∧
        (∀ S, s₀ < S.card → T S = 0) ∧
        (∀ x : V d L, (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (T S) else 0)
          ≤ B / U ^ 2) ∧
        conjugate Y (hubbardModelOp (torusGraph d.toNat L) U) =
          (U:ℂ) • D d L + total (second d L U) + total T

theorem circuit_of_layers {d : Dim} (h : LayerLaw d) : CircuitLaw d := by
  obtain ⟨B,hB,depth,s₀,hs,h⟩ := h
  obtain ⟨u₀,hu₀⟩ := eventually_atTop.1 h
  let C := max (max 4 u₀) (max B (96*depth*B))
  have hc : 4 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hu : u₀ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₁ : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 96*depth*B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨8300,C,by norm_num,hc,s₀,depth,hs,?_⟩
  intro U hU L inst hd
  have hp : 0 < U := hB.trans_le (h₁.trans hU)
  have hL : 3 < L := Nat.le_of_dvd (NeZero.pos _) hd
  obtain ⟨Y,A,n,T,hn,hl,hw,hy,he,ht,htl,hth,htp,hsize,hcost,hform⟩ :=
    hu₀ U (hu.trans hU) L hd
  obtain ⟨hloc,hherm,hper,hshort⟩ := exchange_short (d := d) hp hL
  refine ⟨Y,⟨Pair.short d L U,T⟩,⟨hloc,hherm,hper,htl,hth,htp,hshort,hsize,?_⟩,
    ⟨⟨A,n,hn,hl,hy⟩,hform.trans (total_form U T).symm,he,ht,?_⟩⟩
  · intro x
    apply (hcost x).trans
    rw [exchangeJ]
    field_simp
    linarith
  · intro χ Δ hΔ _ hgrad
    apply (charge_control hp hB.le hn hl hw hy χ Δ hΔ hgrad).trans
    gcongr

end Circuit

end FromZero
