-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MainClaims
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- Positive hole counts in the relevant band on arbitrarily large complete grids,
with an actual quantum ground state. The side in sites can be chosen arbitrarily. -/
theorem positive_sector (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∀ q : ℕ, 0 < q → ∀ B : ℕ,
    ∃ L : ℕ, ∃ _ : NeZero L, B ≤ L ∧ IsEvenTorusSize L ∧ q ∣ L ∧
      Division (d := d) 0 q (corners d L q) ∧
      ∃ h : ℕ, 0 < h ∧ h ≤ torusSites d L ∧
        0 < holeDensity d L h ∧ holeDensity d L h ≤ (1-1/4) * critical d U ∧
        ∃ ρ : Op d L, IsHubbardGround d L U h ρ := by
  filter_upwards [physical_witness d (ν := 1/4) (by norm_num) (by norm_num),
    critical_eventually d] with U hw hc
  intro q hq B
  obtain ⟨L, inst, hL, he, hd, hg, h, hp, hb, hlo, hρ⟩ := hw q hq B
  exact ⟨L, inst, hL, he, hd, hg, h, hp, hb,
    (mul_pos (by norm_num : (0:ℝ) < 1/4) hc.1).trans_le hlo.1, hlo.2, hρ⟩

end FromZero
