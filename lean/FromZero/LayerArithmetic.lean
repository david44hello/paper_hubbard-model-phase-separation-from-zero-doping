-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerPayment
public import FromZero.SelectSurface
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Leaf

lemma layer_arithmetic {a e k y v t u A B P D X Y F J Q H fee : ℝ}
    (he : 0 ≤ e) (hp : 0 ≤ P) (hd : 0 ≤ D)
    (hgain : 9*a*A + B ≤ F + H/2 + fee + e*(P+D) + v)
    (hhot : H ≤ t-u + e*P)
    (hlayer : F + t - u ≤ J + Q + k*X + y*Y + v)
    (hboundary : Q ≤ a*A)
    (hloss : k*X + y*Y ≤ a*A + e*(P+D) + H/2) :
    7*a*A + B ≤ J + fee + 4*e*(P+D) + 2*v := by
  linarith only [hgain,hhot,hlayer,hboundary,hloss,mul_nonneg he hp,mul_nonneg he hd]

lemma surface_mean_split {ι : Type} [Fintype ι] (π : Law ι)
    (E W : ι → ℝ) {a : ℝ} (hw : ∀ i, 0 < π.weight i → W i ≤ a) :
    π.mean (fun i => E i + W i) ≤ π.mean E + a := by
  rw [Law.mean_add]
  exact add_le_add le_rfl ((π.mean_le hw).trans_eq (π.mean_const a))

lemma rate_identity (C s v : ℝ) :
    C * (1+1800+1800^2+4^2) * s * (v / (8*rhoStarConst .d3*s^3)) =
      changeRate C s * v := by
  rw [changeRate,div_eq_mul_inv,div_eq_mul_inv]
  ring

end FromZero.Patch
