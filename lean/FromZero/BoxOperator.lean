-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DenseFloor
public import FromZero.ExchangeUpper
public import ExactHubbard.LayerEdges
public import ExactHubbard.MeasuredInterior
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

open Leaf Coherent Restore
variable {D₀ : Setup} {b m p η : ℝ} {I J : SetOfSites d L} {Ξ : Ensemble d L}

def atomTest (d : Dim) {L : ℕ} [NeZero L] (U m : ℝ) (x : V d L) : Op d L :=
  ((polaronR d U ^ 2:ℝ):ℂ) • (((U-2*d.toReal:ℝ):ℂ) • doubleOp x) +
    ((background d U / polaronR d U ^ d.toNat:ℝ):ℂ) • (1 : Op d L) -
    (m:ℂ) • (emptyOp x - doubleOp x)

def linkTest (d : Dim) {L : ℕ} [NeZero L] (U : ℝ) (x y : V d L) : Op d L :=
  if (torusGraph d.toNat L).Adj x y then ((polaronR d U^2 / 2:ℝ):ℂ) • bondEnergy U x y else 0

def boxTest (Z : Potential d L) (U m : ℝ) (I : SetOfSites d L) : Op d L :=
  (∑ x ∈ I, atomTest d U m x) + (∑ x ∈ I, ∑ y ∈ I, linkTest d U x y) +
    ∑ S ∈ I.powerset, ((polaronR d U ^ 2:ℝ):ℂ) • (Z.short S + Z.tail S)

lemma box_local (hz : Z.good U C ε r) (m : ℝ) (I : SetOfSites d L) :
    LocalOn I (boxTest Z U m I) := by
  refine .add (.add (.finset_sum _ _ fun x hx => ?_)
    (.finset_sum _ _ fun x hx => .finset_sum _ _ fun y hy => ?_))
    (.finset_sum _ _ fun S hs => ?_)
  · exact .sub (.add (.smul _ (.smul _ (Join.local_double hx))) (.smul _ .one))
      (.smul _ (.sub (Join.local_empty hx) (Join.local_double hx)))
  · unfold linkTest
    split
    · exact .smul _ (.mono (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
        (Join.local_bond x y U))
    exact .zero
  have hh (F : Family d L) (hf : Local F) : LocalOn S (F S) :=
    Leaf.local_of_commute (hf S).2.1 (hf S).2.2
  exact .smul _ (.mono (Finset.mem_powerset.mp hs)
    (.add (hh Z.short hz.1) (hh Z.tail hz.2.2.2.1)))

lemma box_avg (Z : Potential d L) (U m : ℝ) (I : SetOfSites d L) (f : Ensemble d L) :
    f.avg (boxTest Z U m I) = box Z U m f I := by
  simp only [boxTest,avg_plus,avg_sum,avg_real,box,termPrice]
  refine congrArg (· + _) (congrArg₂ (· + ·) ?_ ?_)
  · simp only [atomTest,Join.atom,avg_sub,avg_plus,avg_real,avg_identity,Pi.zero_apply,sub_zero,
      mul_one]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold linkTest Join.link
  split <;> simp only [avg_real,avg_zero]

lemma scale_expect (T : Op d L) (ψ : Vec d L) (r : ℝ) :
    expect T ((r:ℂ) • ψ) = r^2 * expect T ψ := by
  rw [expect,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,Complex.re_ofReal_mul,sq]
  rfl

end FromZero.Patch
