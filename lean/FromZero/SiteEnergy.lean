-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StripArea
public import FromZero.StripDefect
public import FromZero.LocalConverse
public import ExactHubbard.WeightedHop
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


/-- Split a term equally among the sites of its support. The
splitting respects translation even for a four-periodic potential. -/
def portion (F : Family d L) (x : V d L) :=
  ∑ S : SetOfSites d L, if x ∈ S then (S.card:ℂ)⁻¹ • F S else 0

def onSite (d : Dim) {L : ℕ} [NeZero L] (U μ : ℝ) (x : V d L) :=
  (U:ℂ) • doubleOp x + ((2*d.toReal - μ / polaronR d U ^ 2 : ℝ):ℂ) •
    (emptyOp x - doubleOp x)

def bondAt (d : Dim) {L : ℕ} [NeZero L] (U : ℝ) (x y : V d L) :=
  if (torusGraph d.toNat L).Adj x y then
    bondHopD (d := d) x y - (exchangeJ U:ℂ) • singletOp x y else 0

def edges (d : Dim) {L : ℕ} [NeZero L] (U : ℝ) (x : V d L) :=
  ((1:ℂ)/2) • ∑ y, bondAt d U x y

def starOp (Z : Potential d L) (U μ : ℝ) (x : V d L) :=
  onSite d U μ x + portion Z.short x + portion Z.tail x + edges d U x

def siteEnergy (Z : Potential d L) (U μ : ℝ) (f : Ensemble d L) (x : V d L) :=
  polaronR d U ^ 2 * (f.avg (starOp Z U μ x) - rawE d U 0)

def energy (Z : Potential d L) (U μ : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :=
  ∑ x ∈ A, siteEnergy Z U μ f x

lemma portion_sum (hf : Local F) :
    ∑ x : V d L, portion F x = total F := by
  unfold portion total
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const]
  by_cases he : S = ∅
  · simp [he,Local.zero hf]
  have hc : (S.card:ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_inv_smul₀ hc]

lemma site_sum (hz : Z.good U C ε r) (μ : ℝ) :
    ∑ x : V d L, starOp Z U μ x = tilted Z U μ := by
  simp only [starOp,onSite,edges,Finset.sum_add_distrib,← Finset.smul_sum,
    portion_sum hz.1,portion_sum hz.2.2.2.1]
  unfold tilted Potential.ham chargeOp localVacancies localDoublons D
  unfold total bondAt
  simp only [Pi.add_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

end FromZero.Patch
