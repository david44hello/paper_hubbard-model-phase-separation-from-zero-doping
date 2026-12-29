-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProfileAccount
public import FromZero.ReadRamps
public import FromZero.AngleSplit
public import FromZero.GradSum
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
    {X Y : Occupation d L} {M K : ℝ}

def width (G : Layout d L) (U : ℝ) (j : ℕ) :=
  rhoStarConst d * G.scale U j ^ d.toNat

def excursionBound (r : ℕ) (M : ℝ) := Real.sqrt (M * (3*(r:ℝ) + 1))

def rough (r : ℕ) (G : Layout d L) :=
  (16*(r:ℝ)/(G.q:ℝ))^2 * (r:ℝ)

def responseBound (d : Dim) (r : ℕ) (M s : ℝ) :=
  excursionBound r M / rhoStarConst d * Real.sqrt s

def gradientConstant (r : ℕ) (ρ : ℝ) :=
  (8*4^r : ℝ)*(8*(r:ℝ))^2*4*ρ + 192*(r:ℝ)*(8*(r:ℝ))^4

def responseWeight (G : Layout d L) (U b c : ℝ) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  G.steep U b c j ^ 2 / G.scale U j ^ (2*d.toNat) *
    (Real.sin (G.angle U b c j false (u G U X j x)) ^ 2 + G.noise U b c j ^ 2)

def mainAngle (G : Layout d L) (U b c : ℝ) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  G.angle U b c j false (u G U X j x)

def readyAt (G : Layout d L) (r : ℕ) (U b c M S : ℝ) (j : ℕ) :=
  1 ≤ G.scale U 0 ∧ G.scale U 0 ≤ G.scale U j ∧
  1 ≤ G.steep U b c j * (Layout.gap b j / 12) ∧
  excursionBound r M / width G U j ≤ 1/8 ∧
  excursionBound r M / width G U j ≤ b/80 ∧
  G.steep U b c j * (excursionBound r M / width G U j) ≤ responseBound d r M (S+1) ∧
  G.steep U b c j ^ 2 * (M * rough r G / width G U j ^ 2) ≤ 1 ∧
  M * rough r G ≤ (1/1000)^2

def coversAngle (r : ℕ) (β : Occupation d L → ℝ) (X : Occupation d L)
    (a e : V d L → ℝ) :=
  ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
    ∀ Y, changes (d := d) Q q X Y →
      (β Y - β X)^2 ≤ ∑ y ∈ Q, (a y + if q then 0 else e y)

end FromZero.Record
