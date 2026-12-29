-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PricePositive
public import FixedU.ProjectedPrices
public import ExactHubbard.PinNumber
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

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open WeakExchange.Geometry Coherent JointState FullCharge CellSurface GluePrice
variable {I J O : Region d L} {R w ς τ ζ η : ℝ} {q l j kc : ℕ}
    {P : Finset (Region d L)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]

variable {n k : ℕ} {g₀ : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}

lemma draw_price_nn (hr : 0 < R) (hw : 0 < w) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hp : CellParams L j l) (K K' : Cells d L R w) (hg : ∀ x, g₀ x * g₀ x = 1)
    (ψ : Recorded d L k) (φ : Recorded d L n) (z : GlueAverage.Draw d L q j l)
    (hi : (GlueAverage.left O z).Nonempty)
    (hb : (GlueAverage.right (GlueAverage.gap R w) O z).Nonempty) :
    0 ≤ FixedU.Marginal.drawCharge hp K K' O C ε ς ζ η τ hg ψ φ z hi hb := by
  unfold FixedU.Marginal.drawCharge
  exact add_nonneg (first_charge_nn hr hw hc he ..) (side_budget_nn hr hw ..)

lemma sampled_price (hr : 0 < R) (hw : 0 < w) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hq : 2 ≤ q) (hp : CellParams L j l) (K K' : Cells d L R w)
    (O : Region d L) (ς ζ η τ : ℝ) (hg : ∀ x, g₀ x * g₀ x = 1)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (ψ : Recorded d L k) (φ : Recorded d L n)
    (hn : ∀ z : GlueAverage.Draw d L q j l, (GlueAverage.left O z).Nonempty ∧
      (GlueAverage.right (GlueAverage.gap R w) O z).Nonempty) :
    (GlueAverage.draws d L hq j l).mean (fun z => periodicMean d fun t =>
      FixedU.Marginal.drawCharge hp K K' O C ε ς ζ η τ hg ψ (φ.shift hu t) z (hn z).1 (hn z).2) ≤
    samples d * FixedU.Marginal.meanCharge hq hp K K' O C ε ς ζ η τ hg hu ψ φ hn := by
  rw [FixedU.Marginal.meanCharge,← Law.mean_scale]
  refine Law.mean_le _ fun z _ => sample_mean (w := fun t =>
    FixedU.Marginal.drawCharge hp K K' O C ε ς ζ η τ hg ψ (φ.shift hu t) z (hn z).1 (hn z).2) ?_
  exact fun t => draw_price_nn hr hw hc he hp K K' hg ψ (φ.shift hu t) z (hn z).1 (hn z).2

end FromZero.Patch
