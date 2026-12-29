-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Labels
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match Labels
variable {d : Dim} {L : ℕ} [NeZero L]

def restricted (X Y : Occupation d L) (S : SetOfSites d L) :=
  compatible (d := d) X Y S ∧
  ((doublons (d := d) X) ∩ S).card = ((doublons (d := d) Y) ∩ S).card

def restrictedOsc (β : Occupation d L → ℝ) (X : Occupation d L) (S : SetOfSites d L) :=
  sSup {r | ∃ Y Z : Occupation d L, restricted (d := d) X Y S ∧
    restricted (d := d) X Z S ∧ r = |β Y - β Z|}

def nodePrice (Z : Potential d L) (U : ℝ) (β : Occupation d L → ℝ) (X : Occupation d L) : ℝ :=
  polaronR d U ^ 2 * ((1/2:ℝ) *
    (∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y ∧
        occupancy (d := d) X x ≠ 1 ∧ occupancy (d := d) X y = 1 then
      (β X - β (exchanged (d := d) X x y))^2 else 0) +
    2 * ∑ S, (onorm (d := d) (Z.short S) * restrictedOsc (d := d) β X S ^ 2 +
      onorm (d := d) (Z.tail S) * Osc (d := d) β X S ^ 2))

def NodeBound (Z : Potential d L) (G : Layout d L) (U ε b c₅ C Cs : ℝ) : Prop :=
  ∀ i ≤ G.k, ∀ a ∈ G.centers i, ∀ X, allowed (defects (d := d) X) →
    let β := fun Y => G.angle U b c₅ i false (u G U Y i a)
    let W := bare (d := d) (L := L)
    let g := profile G i a
    let D := defects (d := d) X
    let ℓ := G.scale U i
    (u G U X i a < 1/2 → nodePrice Z U β X = 0) ∧
    nodePrice Z U β X ≤
      G.steep U b c₅ i ^ 2 / ℓ ^ (2*d.toNat) *
      (Real.sin (β X) ^ 2 + G.noise U b c₅ i ^ 2) *
      (C / G.scale U 0 ^ 2 * ℓ ^ d.toNat +
        Cs * polaronR d U ^ 2 * (pathCost W D g + ε * exchangeJ U * count W D g))

/-- At every torus in the construction we use the exact conjugated operator. -/
structure Setup where
  C₀ : ℝ
  C : ℝ
  s₀ : ℕ
  depth : ℕ
  hc : 0 < C₀
  hu : 4 ≤ C
  hs : 3 ≤ s₀

def Applies (D : Setup) (U : ℝ) (Z : Potential d L) :=
  D.C ≤ U ∧ 4 ∣ L ∧ Z.good U D.C₀ (D.C/U) D.s₀ ∧
    ∃ Y : RotationAt d L, Realization (d := d) Y Z U D.C D.depth

def PriceLaw (d : Dim) : Prop :=
  ∀ D : Setup, ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Set.Ioc (0:ℝ) (1/8),
    ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop, ∃ Cs : ℝ, 0 < Cs ∧
      ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L,
      Applies D U Z → ∀ G : Layout d L, G.growth U →
      G.scale U 0 ∈ Set.Icc S (S+1) → NodeBound Z G U (D.C/U) b c₅ C Cs

/-- m₀ in the energy units of Section 5. A proof that the derivative exists
is needed before using a supporting line through the origin. -/
def mZero (d : Dim) (U : ℝ) :=
  polaronR d U ^ 2 * derivWithin (hubEnergy d U) (Set.Ici 0) 0

def grandCost (Z : Potential d L) (U : ℝ) (h : ℕ) (ψ : Vec d L) : ℝ :=
  polaronR d U ^ 2 * (expect (Z.ham U) ψ +
    (2 * d.toReal * h - rawE d U 0 * torusSites d L) * ‖ψ‖^2) -
    mZero d U * h * ‖ψ‖^2

def gapCost (d : Dim) (U b m : ℝ) := (m - mZero d U) * (8*b - 2*b) * rhoStarConst d

def supportAt (d : Dim) (U b m : ℝ) :=
  supportLine (Set.Icc (0:ℝ) (polaronR d U ^ d.toNat)) (scaled d U) (upper d b) m

def avg (ψ : Vec d L) (f : Occupation d L → ℝ) := ∑ X, ‖ψ X‖^2 * f X

def penalty (G : Layout d L) (U b c₅ : ℝ) (s : G.Record) (X : Occupation d L) :=
  G.scale U 0 ^ (d.toNat-1) * P G U s X +
    polaronR d U ^ 2 * U * Jcost G U b c₅ s X

def Supported (G : Layout d L) (U b c₅ : ℝ) (s : G.Record) (ψ : Vec d L) :=
  ∀ X, amp G U b c₅ s X = 0 → ψ X = 0

def ChainBound (G : Layout d L) (Z : Potential d L) (U ε b c₄ c₅ a : ℝ) : Prop :=
  (∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
    (∑ s ∈ leaves G, let f := branch G U b c₅ s ψ
      grandCost Z U h f - c₄ * avg (d := d) f (penalty G U b c₅ s)) - a*h ≤
        grandCost Z U h ψ) ∧
  ∀ s ∈ leaves G, ∀ X, allowed (defects (d := d) X) → amp G U b c₅ s X ≠ 0 →
    let D := defects (d := d) X
    ((G.scale U 0 ^ 2)⁻¹ + ε * polaronR d U ^ (-d.toReal)) *
      count (bare (d := d)) D (seed G U b c₅ s) ≤
    c₄ * penalty G U b c₅ s X + a * ((holes D).card - (doubles D).card : ℕ)

def LeafBound (G : Layout d L) (Z : Potential d L) (U b c₅ m c c₆ C a η : ℝ) : Prop :=
  ∀ h ≤ torusSites d L, ∀ s ∈ leaves G, ∀ ψ ∈ sectorH d L h,
    Supported G U b c₅ s ψ → ‖ψ‖ = 1 →
    interface d b (G.scale U 0) c * avg (d := d) ψ (fun X => P G U s X) +
      gapCost d U b m / 2 * interiorVolume G U s +
      c₆ * polaronR d U ^ 2 * U * avg (d := d) ψ (Jcost G U b c₅ s) -
      C * a * h - η * volume d U L ≤ grandCost Z U h ψ

/-- A single error function shared by the chain and leaf statements. Its
arguments are b, c₅, the actual rounded initial side, the level and its side. -/
abbrev Rate := ℝ → ℝ → ℝ → ℕ → ℝ → ℝ
def errorAt (a : Rate) (G : Layout d L) (U b c₅ : ℝ) :=
  a b c₅ (G.scale U 0) G.k (G.scale U G.k)

def rangeOf (G : Layout d L) (M k : ℕ) (U S : ℝ) :=
  standard G U ∧ G.M = M ∧ G.k = k ∧ G.scale U 0 ∈ Set.Icc S (S+1)

/-- The depth threshold is common to all rounded base widths in the
interval. This is needed when choosing scales before the repulsion. -/
def UniformFast (S : ℝ) (a : ℝ → ℕ → ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Icc S (S+1), ∀ i ℓ, s^(10^i : ℕ) ≤ ℓ → 0 ≤ a s i ℓ) ∧
  ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ i : ℕ in atTop, ∀ s ∈ Set.Icc S (S+1),
    ∀ ℓ ≥ s^(10^i : ℕ), a s i ℓ * ℓ^n ≤ δ

def Chain (d : Dim) (D : Setup) (a : Rate) (limit : ℝ → ℝ) : Prop :=
  (∀ c₄ : ℝ, 0 < c₄ → limit c₄ ∈ Set.Ioc (0:ℝ) 1) ∧
  ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M → ∀ c₄ : ℝ, 0 < c₄ →
    ∀ c₅ ∈ Set.Ioc (0:ℝ) (limit c₄), ∀ᶠ S : ℝ in atTop,
      UniformFast S (a b c₅) ∧
      ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
        ∀ G : Layout d L, rangeOf G M G.k U S →
          ChainBound G Z U (D.C/U) b c₄ c₅ (errorAt a G U b c₅)

def Leaf (d : Dim) (D : Setup) (a : Rate) (limit : ℝ → ℝ) (b₀ c c₆ : ℝ) : Prop :=
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c₅ ∈ Set.Ioc (0:ℝ) (limit c₄),
    ∀ᶠ S : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
      ∀ m : ℝ, supportAt d U b m → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
        ∀ G : Layout d L, rangeOf G M k U S →
          LeafBound G Z U b c₅ m c c₆ C (errorAt a G U b c₅) η

def ChainLaw (d : Dim) := ∀ D : Setup, ∃ a limit, Chain d D a limit

def LeafLaw (d : Dim) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ c c₆ : ℝ, 0 < c ∧ 0 < c₆ ∧
    ∀ D : Setup, ∃ a limit, Chain d D a limit ∧ Leaf d D a limit b₀ c c₆

end FromZero
