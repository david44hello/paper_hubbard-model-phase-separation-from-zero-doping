-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NormalForm
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit
variable {d : Dim} {L : ℕ} [NeZero L] {n : ℕ} {A : ℕ → Family d L}

/-- The circuit on the whole Fock space associated to a finite list of layers. -/
def gates (hl : ∀ j ≤ n, Layer (A j)) : RotationAt d L :=
  Unitary.linearIsometryEquiv ⟨unitaryProduct A n,
    unitaryProduct_mem_unitary (fun j hj S => ((hl j hj).2.1 S).1)⟩

lemma gates_map (hl : ∀ j ≤ n, Layer (A j)) :
    (gates hl).toContinuousLinearEquiv.toContinuousLinearMap = unitaryProduct A n := rfl

lemma product_commute (W : Vec d L →L[ℂ] Vec d L)
    (h : ∀ j ≤ n, Commute (clTotal (A j)) W) :
    Commute (unitaryProduct A n) W := by
  induction n with
  | zero => exact (h _ le_rfl).exp_left
  | succ n ih => exact (h _ le_rfl).exp_left.mul_left (ih fun j hj => h j (by omega))

lemma periodic_commute {a : Family d L} (ha : periodic a) (t : V d L)
    (ht : fourShift (d := d) t) {u : Occupation d L → ℝ} (hu : Spin.shiftSigns (d := d) t u) :
    Commute (clTotal a) (shiftMap t u) := by
  apply ContinuousLinearMap.ext
  have h := Spin.Transports.sumOn Finset.univ a (fun S => a (Spin.shiftS (d := d) t S))
    (ha t ht u hu)
  rw [Equiv.sum_comp (Spin.shiftS (d := d) t) a] at h
  exact h

theorem gates_preserve (hl : ∀ j ≤ n, Layer (A j))
    (hs : ∀ j ≤ n, SupportedFamily (A j)) (k : ℕ) (ψ : Vec d L) :
    gates hl ψ ∈ electronSector (V d L × Fin 2) k ↔ ψ ∈ electronSector (V d L × Fin 2) k := by
  have h := product_commute (A := A) (n := n) (allElectrons d L)
    fun j hj => clTotal_number (hs j hj)
  have he : allElectrons d L (gates hl ψ) = gates hl (allElectrons d L ψ) :=
    DFunLike.congr_fun h.eq.symm ψ
  rw [sector_iff_eigen,sector_iff_eigen,he,← map_smul,(gates hl).injective.eq_iff]

theorem gates_shift (hl : ∀ j ≤ n, Layer (A j)) (hp : ∀ j ≤ n, periodic (A j))
    (t : V d L) (ht : fourShift (d := d) t) (u : Occupation d L → ℝ)
    (hu : Spin.shiftSigns (d := d) t u) (ψ : Vec d L) :
    gates hl (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
      Spin.pull (Spin.shiftO (d := d) t) u (gates hl ψ) :=
  DFunLike.congr_fun (product_commute (A := A) (n := n) (shiftMap t u)
    (fun j hj => periodic_commute (hp j hj) t ht hu)).eq ψ

/-- Finite layer estimates before extracting the unitary and symmetries. -/
def Expansion (d : Dim) :=
  ∃ B : ℝ, 0 < B ∧ ∃ depth s₀ : ℕ, 3 ≤ s₀ ∧ ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L →
      ∃ (A : ℕ → Family d L) (n : ℕ) (T : Family d L), n < depth ∧
        ∃ hl : ∀ j ≤ n, Layer (A j),
        (∀ j ≤ n, SupportedFamily (A j)) ∧ (∀ j ≤ n, periodic (A j)) ∧
        (∀ j ≤ n, weight 1 (A j) ≤ B/U) ∧
        Local T ∧ Hermitian T ∧ periodic T ∧
        (∀ S, s₀ < S.card → T S = 0) ∧
        (∀ x : V d L, (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (T S) else 0)
          ≤ B / U ^ 2) ∧
        conjugate (gates hl) (hubbardModelOp (torusGraph d.toNat L) U) =
          (U:ℂ) • D d L + total (second d L U) + total T

theorem layer_of_expansion (h : Expansion d) : LayerLaw d := by
  obtain ⟨B,hb,k,s,hs,h⟩ := h
  refine ⟨B,hb,k,s,hs,?_⟩
  filter_upwards [h] with U hu
  intro L inst hd
  obtain ⟨A,n,T,hn,hl,ha,hp,hw,ht⟩ := hu L hd
  exact ⟨gates hl,A,n,T,hn,hl,hw,gates_map hl,gates_preserve hl ha,gates_shift hl hp,ht⟩

theorem circuit_of_expansion (h : Expansion d) : CircuitLaw d :=
  circuit_of_layers (layer_of_expansion h)

end Circuit

end FromZero
