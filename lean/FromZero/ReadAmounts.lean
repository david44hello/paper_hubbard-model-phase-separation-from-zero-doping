-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafDebits
public import FromZero.ChainRate
public import FromZero.VoidBoundary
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
variable {t : G.Record} {i : ℕ} {δ a : ℝ}

/-- Blocks whose leading price may be nonzero. -/
def charged (G : Layout d L) (U : ℝ) (t : G.Record) (X : Occupation d L) (i : ℕ) :=
  (G.centers i).filter fun y => G.tag t i y ≠ .none ∧ 1/2 ≤ u G U X i y

def nonfullCount (G : Layout d L) (U : ℝ) (t : G.Record) (X : Occupation d L) (i : ℕ) :=
  (((charged G U t X i).filter fun y => G.tag t i y ≠ .full).card : ℝ)

def leadingPart (G : Layout d L) (U b c A : ℝ) (t : G.Record) (X : Occupation d L) (i : ℕ) :=
  G.steep U b c i ^ 2 / G.scale U i ^ (2*d.toNat) *
    (A / G.scale U 0 ^ 2 * G.scale U i ^ d.toNat) *
    (nonfullCount G U t X i + G.noise U b c i ^ 2 * (charged G U t X i).card)

def pathPart (G : Layout d L) (U b c ε : ℝ) (t : G.Record) (X : Occupation d L) :=
  polaronR d U ^ 2 * Real.sqrt U * (Jcost G U b c t X + ε * exchangeJ U *
    count (bare (d := d)) (defects (d := d) X) (seed G U b c t))

def finePart (G : Layout d L) (U F : ℝ) (t : G.Record) (X : Occupation d L) :=
  F / G.scale U 0 ^ 2 * ∑ y ∈ N G t, ind (1/40 ≤ n G X 0 y)

def surfaceCost (G : Layout d L) (U : ℝ) (t : G.Record) (X : Occupation d L) :=
  G.scale U 0 ^ (d.toNat-1) * Labels.P G U t X

def surfaceControl (G : Layout d L) (U b k : ℝ) (t : G.Record) (X : Occupation d L) :=
  (∀ i ≤ G.k, k * Layout.gap b i * G.scale U i ^ (d.toNat-1) * nonfullCount G U t X i ≤
    surfaceCost G U t X) ∧
  ∀ i < G.k, (charged G U t X i).card * G.scale U i ^ d.toNat ≤
    3^d.toNat * G.scale U (i+1) ^ d.toNat * Labels.P G U t X

end FromZero.Record
