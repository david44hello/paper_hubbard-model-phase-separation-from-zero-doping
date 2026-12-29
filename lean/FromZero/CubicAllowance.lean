-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CubicCosts
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
variable {L n r h : ℕ} [NeZero L] {G : Layout .d3 L}
    {t : G.Record} {P₀ : Recorded .d3 L n}
    {C C₂ b w U c : ℝ}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ}
    {A I : Region .d3 L} {u : Draw .d3 G.q} {π : Law (Region .d3 L)}

def bulkRate (C μ δ R s : ℝ) (l : ℕ) :=
  C * (1+|R^2*μ|) * δ * s^3 + C * 12 * ((l:ℝ)/R) * s^2

def changeRate (C s : ℝ) :=
  C * (1+1800+1800^2+4^2) * s / (8*rhoStarConst .d3*s^3)

/-- The factors of the macroscopic charge and of each type of error
are independent of the state. The kinetic term can spend half its gain. -/
structure LayerSpend (M : ℕ) (s U R P Q H a e : ℝ) : Prop where
  bulk : 0 ≤ P
  change : 0 ≤ Q
  surface : 10692 * regionFactor M s / R ≤ a
  area : P * regionRate M s + Q * (24 * (rhoStarConst .d3*s^3) * ((2*M+1:ℕ):ℝ)^3) ≤ a*s^2
  pair : P * (4 / (rhoStarConst .d3 * s^3)) + Q * 508 ≤ e * (R^2 * U)
  path : P * (2*s^5 / (rhoStarConst .d3 * s^3)) + Q * (2*s^5) ≤ e * (R^2 * U)
  kinetic : Q * H ≤ 1/2

lemma combine_costs {M : ℕ} {s U R P Q H a e v y j k X Y : ℝ}
    (hs : LayerSpend M s U R P Q H a e)
    (hv : 0 ≤ v) (hy : 0 ≤ y) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hX : X ≤ regionRate M s * v + 4 / (rhoStarConst .d3 * s^3) * y +
      2*s^5 / (rhoStarConst .d3 * s^3) * j)
    (hY : Y ≤ 24 * (rhoStarConst .d3*s^3) * ((2*M+1:ℕ):ℝ)^3 * v + 508*y +
      2*s^5*j + H*k) :
    P * X + Q * Y ≤ a * (s^2*v) + e * (R^2 * U * y + R^2 * U * j) + k / 2 := by
  linarith only [mul_le_mul_of_nonneg_left hX hs.bulk,mul_le_mul_of_nonneg_left hY hs.change,
    mul_le_mul_of_nonneg_right hs.area hv,mul_le_mul_of_nonneg_right hs.pair hy,
    mul_le_mul_of_nonneg_right hs.path hj,mul_le_mul_of_nonneg_right hs.kinetic hk]

end FromZero.Patch
