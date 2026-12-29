-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MoveEnergy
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

open CellSurface
variable {q : ℕ}

def offset (d : Dim) {L : ℕ} [NeZero L] (s : V d L) : V d L :=
  fun i => (((s i).val % 4 : ℕ) : ZMod L)

lemma offset_fits (hq : 4 ≤ q) (s : V d L) :
    ∃ u : Draw d q, shiftSite (L := L) u = offset d s :=
  ⟨fun i => ⟨(s i).val % 4,lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hq⟩,rfl⟩

lemma residual_period (d : Dim) (s : V d L) : fourShift (d := d) (s - offset d s) := by
  refine ⟨fun i => (((s i).val / 4 : ℕ) : ZMod L),?_⟩
  funext i
  change s i - (((s i).val % 4:ℕ):ZMod L) = (4:ℕ) • (((s i).val / 4 : ℕ):ZMod L)
  rw [sub_eq_iff_eq_add',nsmul_eq_mul]
  have hh := congrArg (fun n : ℕ => (n : ZMod L)) (Nat.mod_add_div (s i).val 4)
  push_cast at hh
  simpa using hh.symm

lemma translate_sum (A : SetOfSites d L) (s : V d L) (f : V d L → ℝ) :
    ∑ x ∈ shiftRegion A s, f x = ∑ x ∈ A, f (x+s) :=
  Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)

lemma all_shifts (A : SetOfSites d L) (f : V d L → ℝ) :
    (∑ s : V d L, ∑ x ∈ A, f (s+x)) = (A.card:ℝ) * ∑ x, f x := by
  rw [Finset.sum_comm]
  have h (x : V d L) : (∑ s, f (s+x)) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight x) f
  simp only [h,Finset.sum_const,nsmul_eq_mul]

lemma ref_energy (hz : Z.good U C ε r) (μ : ℝ) (f : Ensemble d L) (A : SetOfSites d L) :
    (∑ s : V d L, energy Z U μ (translated (s - offset d s) f) (shiftRegion A (offset d s))) =
      (A.card:ℝ) * energy Z U μ f Finset.univ := by
  refine Eq.trans ?_ (all_shifts A (siteEnergy Z U μ f))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [energy,translate_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [shift_site hz (residual_period d s),show s-offset d s+(x+offset d s)=s+x by abel]

lemma ref_count (f : Ensemble d L) (A : SetOfSites d L) :
    (∑ s : V d L, ∑ x ∈ shiftRegion A (offset d s), count (translated (s-offset d s) f) x) =
      (A.card:ℝ) * ∑ x, count f x := by
  refine Eq.trans ?_ (all_shifts A (count f))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [translate_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [shift_count,show s-offset d s+(x+offset d s)=s+x by abel]

lemma ref_cost (f : Ensemble d L) (U : ℝ) (A : SetOfSites d L) (r : ℕ) :
    (∑ s : V d L, defectFee U (translated (s-offset d s) f)
      (Leaf.strip (shiftRegion A (offset d s)) r)) =
      ((Leaf.strip A r).card:ℝ) * defectFee U f Finset.univ := by
  simp only [defectFee,Leaf.strip_shift,← Finset.mul_sum]
  rw [ref_count,mul_left_comm]

end FromZero.Patch
