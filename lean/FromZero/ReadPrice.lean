-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadEdges
public import FromZero.ReadDiagonal
public import FromZero.ReadAverages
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

/-- Local estimates before multiplication by the energy scale. The
second estimate is charged only to the tail of the Hamiltonian. -/
def priced (r j : ℕ) (w : Mark → Occupation d L → ℝ)
    (f g : Occupation d L → ℝ) :=
  ∀ X, Match.allowed (defects (d := d) X) →
    ∃ a e : V d L → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ e x) ∧ (∑ x, a x ≤ f X) ∧
      (∑ x, e x ≤ g X) ∧ covered (d := d) r j w X a e

def duePrice (r : ℕ) (C₀ U ε : ℝ) (f g : Occupation d L → ℝ) (X : Occupation d L) :=
  polaronR d U ^ 2 *
    (totalCost d C₀ * (4^r * f X) + ε * exchangeJ U * (4^r * g X))

theorem read_price (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀)
    (he : ε ∈ Set.Icc (0:ℝ) 1) (hz : Z.good U C₀ ε r)
    (hn : readNorm (d := d) j w) {f g : Occupation d L → ℝ}
    (hb : priced (d := d) r j w f g) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    (∑ m ∈ labels j, grandCost Z U h (weighted (d := d) (w m) ψ)) - grandCost Z U h ψ ≤
      avg (d := d) ψ (duePrice (d := d) r C₀ U ε f g) := by
  obtain ⟨a,e,ha,hg,hf',hg',h⟩ := read_average hb hh hψ
  have h₁ := read_family hn hu hr hc he hz ψ a e ha hg h
  have h₂ := read_bonds hn hu hr ψ a ha (fun Q hQ => by simpa using h Q hQ true)
  have hj : 0 ≤ exchangeJ U := div_nonneg (by norm_num) (by linarith only [hu])
  rw [read_grand hn,interactions,apply_read_add]
  unfold duePrice
  simp only [avg_times,avg_plus]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine le_trans (add_le_add h₁ h₂) ?_
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left hf' (zero_le_one.trans (totalCost_ge d hc)))
    (mul_le_mul_of_nonneg_left hg' (mul_nonneg he.1 hj)))
  unfold totalCost
  ring

end FromZero.Record
