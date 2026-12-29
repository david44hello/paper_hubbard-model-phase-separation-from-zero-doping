-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CircuitTrace
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Circuit
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {n j : ℕ}
  {U : ℝ} {A W : ℕ → Family d L}

/-- The exact family remaining after j rotations, with the on-site
penalty separated out. -/
def evolve (A W : ℕ → Family d L) : ℕ → Family d L
  | 0 => hops
  | j+1 => familySum (corrTerm (A j) (evolve A W j) (W j))

structure Schedule (U : ℝ) (n : ℕ) (A W : ℕ → Family d L) : Prop where
  layer : ∀ j ≤ n, Layer (A j)
  supp : ∀ j ≤ n, SupportedFamily (A j)
  sym : ∀ j ≤ n, periodic (A j)
  removed : ∀ j ≤ n, SupportedFamily (W j) ∧ Hermitian (W j) ∧ periodic (W j) ∧ boundedSize 3 (W j)
  cancel : ∀ j ≤ n, AdSeries.ad (clTotal (A j)) (BeforeCut.penalty d L U) = -clTotal (W j)

lemma Schedule.rate (p : Schedule U n A W) (ha : ∀ j ≤ n, weight 1 (A j) ≤ 1/32)
    (hj : j ≤ n) : SumsTo (corrTerm (A j) (evolve A W j) (W j)) (evolve A W (j+1)) := by
  have haux (i : ℕ) (hi : i ≤ n) (hs : SupportedFamily (evolve A W i)) :
      SumsTo (corrTerm (A i) (evolve A W i) (W i)) (evolve A W (i+1)) := by
    exact layer_corr_sums (p.supp i hi) hs (p.removed i hi).1 (le_refl 0)
      zero_lt_one (by linarith [ha i hi])
  apply haux j hj
  induction j with
  | zero => exact hop_family d L
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have hs := ih hj'
    exact SupportedFamily.hasSum (layer_corrTerm_supported (p.supp j hj') hs (p.removed j hj').1)
      (haux j hj' hs)

theorem Schedule.trace (p : Schedule U n A W) (ha : ∀ j ≤ n, weight 1 (A j) ≤ 1/32) :
    Trace U n A (evolve A W) W :=
  ⟨rfl,p.layer,p.supp,p.sym,p.removed,p.cancel,fun _ h => p.rate ha h⟩

/-- To build the circuit it suffices to select small, disjoint generators
that cancel the indicated terms and bound the final weighted error. -/
def Scheduled (d : Dim) :=
  ∃ B : ℝ, 0 < B ∧ ∃ depth : ℕ, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L →
    ∃ (A W : ℕ → Family d L) (n : ℕ), n < depth ∧ Schedule U n A W ∧
      (∀ j ≤ n, weight 1 (A j) ≤ B/U) ∧
      weight 0 (evolve A W (n+1) - second d L U) ≤ B / U^2

theorem expansion_of_schedule (hs : Scheduled d) : Expansion d := by
  obtain ⟨B,hB,N,h⟩ := hs
  refine ⟨B,hB,N,3^(N+2),le_self_pow₀ (by decide) (by omega),?_⟩
  filter_upwards [h,eventually_ge_atTop (32*B)] with U hU hu
  intro L inst hd
  obtain ⟨A,W,n,hn,p,hw,he⟩ := hU L hd
  have hpos : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hb : B/U ≤ 1/32 := (div_le_iff₀ hpos).mpr (by linarith only [hu])
  have tr := p.trace fun i hi => (hw i hi).trans hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tr.remainder
  refine ⟨A,n,evolve A W (n+1) - second d L U,hn,p.layer,p.supp,p.sym,hw,h₁,h₂,h₃,
    fun S hS => h₄ S ?_,?_,tr.exact_rotation⟩
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : n+2 ≤ N+2)) hS
  · intro x
    simpa only [zero_mul,Real.exp_zero,one_mul] using weight_at he x

theorem circuit_of_schedule (h : Scheduled d) : CircuitLaw d :=
  circuit_of_expansion (expansion_of_schedule h)

end FromZero.Circuit
