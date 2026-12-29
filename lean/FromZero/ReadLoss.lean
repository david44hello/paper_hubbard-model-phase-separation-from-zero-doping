-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NodeCost
public import FromZero.PairToSite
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

def readNorm (j : ℕ) (w : Mark → Occupation d L → ℝ) :=
  ∀ X, ∑ m ∈ labels j, (w m X)^2 = 1

def charge (j : ℕ) (w : Mark → Occupation d L → ℝ) (X Y : Occupation d L) :=
  1 - ∑ m ∈ labels j, w m X * w m Y

def readOp (j : ℕ) (w : Mark → Occupation d L → ℝ) (ψ : Vec d L) (A : Op d L) :=
  (∑ m ∈ labels j, expect A (weighted (d := d) (w m) ψ)) - expect A ψ

def entryPrice (j : ℕ) (w : Mark → Occupation d L → ℝ)
    (Q : SetOfSites d L) (q : Bool) (X Y : Occupation d L) :=
  if changes (d := d) Q q X Y then charge (d := d) j w X Y else 0

def rowPrice (j : ℕ) (w : Mark → Occupation d L → ℝ) (Q : SetOfSites d L)
    (q : Bool) (X : Occupation d L) :=
  ∑ Y, entryPrice (d := d) j w Q q X Y

def weights (G : Layout d L) (U b c : ℝ) (j : ℕ) (x : V d L) (m : Mark) (X : Occupation d L) :=
  factor G U b c j x X m

def covered (r j : ℕ) (w : Mark → Occupation d L → ℝ) (X : Occupation d L) (a e : V d L → ℝ) :=
  ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
    ∀ Y, changes (d := d) Q q X Y →
      charge (d := d) j w X Y ≤ ∑ x ∈ Q, (a x + if q then 0 else e x)

lemma norm_weights (hj : j ≤ G.k) (hx : x ∈ G.centers j) (U b c : ℝ) :
    readNorm (d := d) j (weights G U b c j x) := by
  intro X
  simpa only [chance,hx,ite_true,labels,Finset.sum_filter,weights] using
    chance_sum G U b c X ⟨j,Nat.lt_succ_of_le hj⟩ x

omit [NeZero L] in
lemma charge_sq (hn : readNorm (d := d) j w) (X Y : Occupation d L) :
    2 * charge (d := d) j w X Y = ∑ m ∈ labels j, (w m X - w m Y)^2 := by
  simp only [charge,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,← Finset.mul_sum,hn X,hn Y]
  ring

omit [NeZero L] in
lemma charge_nonneg (hn : readNorm (d := d) j w) (X Y : Occupation d L) :
    0 ≤ charge (d := d) j w X Y := by
  have h : 0 ≤ 2 * charge (d := d) j w X Y := by
    rw [charge_sq hn]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_right h (by norm_num)

omit [NeZero L] in
lemma charge_symm (j : ℕ) (w : Mark → Occupation d L → ℝ) (X Y : Occupation d L) :
    charge (d := d) j w X Y = charge (d := d) j w Y X := by
  simp only [charge,mul_comm]

end FromZero.Record
