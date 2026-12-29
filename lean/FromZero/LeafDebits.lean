-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PriceProof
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

/-- The leading term of a read, with a common price for the paths. -/
def pathBill (G : Layout d L) (U ε : ℝ) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  polaronR d U ^ 2 * (blockPaths G j x X + ε * exchangeJ U * blockCountAt G j x X)

def mainBill (G : Layout d L) (U ε A B : ℝ) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  (if 1/2 ≤ u G U X j x then A / G.scale U 0 ^ 2 * G.scale U j ^ d.toNat else 0) +
    B * pathBill G U ε j x X

def fineBill (G : Layout d L) (U ε F : ℝ) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  (if 1/40 ≤ n G X j x then F / G.scale U 0 ^ 2 else 0) + F * pathBill G U ε j x X

def debit (G : Layout d L) (U b c ε A B F : ℝ) : ReadCost d L :=
  fun j x m X => if m = .none then 0 else
    seedNodeWeight G U b c j m * mainBill G U ε A B j x X +
    if j = 0 ∧ m ≠ .full then fineBill G U ε F j x X else 0

def meanDebit (G : Layout d L) (U b c ε A B F : ℝ) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  responseWeight G U b c j x X * mainBill G U ε A B j x X +
    if j = 0 then Real.sin (mainAngle G U b c j x X)^2 * fineBill G U ε F j x X else 0

/-- The two Lipschitz factors for the auxiliary angles. -/
def mixRate (b M w : ℝ) := (16/b)^2 * M / w^2

def fineGeom (b M w v t : ℝ) :=
  (if b/9 ≤ v ∧ v ≤ b then mixRate b M w else 0) +
    if 1/40 ≤ t ∧ t ≤ 1/15 then 8192*M else 0

def finePath (b M w : ℝ) := mixRate b M w + 8192*M

def fineSmall (G : Layout d L) (U b M : ℝ) (j : ℕ) (x : V d L)
    (X : Occupation d L) := fineGeom b M (width G U j) (u G U X j x) (n G X j x)

def priceBySite (U ε C₀ : ℝ) (a e : V d L → ℝ) :=
  polaronR d U ^ 2 * (totalCost d C₀ * (∑ x, a x) + ε * exchangeJ U * (∑ x, e x))

def multiplier (r : ℕ) := 4 * (4:ℝ)^r

def fineCap (d : Dim) (r : ℕ) (M K C₀ b : ℝ) :=
  let H := totalCost d C₀
  let ρ := rhoStarConst d
  let A := (16/b)^2 * M / ρ^2
  let D := gradientConstant r ρ
  let D₀ := gradientConstant r (1/4)
  H * (A * D + 8192 * M * D₀) + (A + 8192 * M) * (H + K)

def fineCondition (G : Layout d L) (U b : ℝ) :=
  1 ≤ width G U 0 ∧ 1/40 ≤ b/9 * width G U 0

lemma debit_none (G : Layout d L) (U b c ε A B F : ℝ) (j : ℕ) (x : V d L)
    (X : Occupation d L) : debit G U b c ε A B F j x .none X = 0 := by simp [debit]

end FromZero.Record
