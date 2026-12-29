-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CollarDefects
public import FromZero.FillPrice
public import FromZero.ExchangeLimit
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

open Labels Leaf
variable {G : Layout d L} {t : G.Record} {D₀ : Setup} {b c δ S η m : ℝ} {M h : ℕ}
    {I : SetOfSites d L} {u : Draw d G.q} {n : ℕ} {P₀ : Recorded d L n}

def affordable (G : Layout d L) (D₀ : Setup) (U δ : ℝ) : Prop :=
  Cheap G D₀ U δ ∧
  2 * (D₀.C/U) * collarFactor d G.M (G.scale U 0) ≤ δ ∧
  localRate d D₀.C₀ / polaronR d U ^ d.toNat * bandCost d G.M (G.scale U 0) ≤ δ ∧
  1088 * (d.toNat:ℝ) ≤ δ * U ∧
  localRate d D₀.C₀ * 4 ≤ δ * U ∧
  localRate d D₀.C₀ * (2*G.scale U 0 ^ (d.toNat+2)) ≤ δ * U

lemma rate_nn (d : Dim) (D₀ : Setup) : 0 ≤ localRate d D₀.C₀ :=
  mul_nonneg (Nat.cast_nonneg _) D₀.hc.le

theorem affordable_eventually (d : Dim) (D₀ : Setup) (M : ℕ) (hS : 1 ≤ S) (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L,
      rangeOf G M G.k U S → affordable G D₀ U δ := by
  have hr : Tendsto (polaronR d) atTop atTop := by
    have ht := (FixedU.size_large d).comp FixedU.small_exchange
    exact ht.congr fun U => by
      simp [Function.comp_apply,show 4 / exchangeJ U = U from exchange_of_inverse U]
  let K := localRate d D₀.C₀
  have hk : 0 ≤ K := rate_nn d D₀
  filter_upwards [inexpensive d D₀ M hS hδ,radius_large d,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (2*D₀.C*collarFactor d M (S+1) / δ),
    hr.eventually_ge_atTop (K*bandCost d M (S+1) / δ),
    eventually_ge_atTop (1088*(d.toNat:ℝ) / δ),eventually_ge_atTop (K * 4 / δ),
    eventually_ge_atTop (K * (2*(S+1)^(d.toNat+2)) / δ)]
    with U hq hR hu h₁ h₂ h₃ h₄ h₅
  intro L inst G hg
  have hs := (unit_volume_pos G hu 0).le
  have hc : 0 ≤ D₀.C := by linarith only [D₀.hu]
  refine ⟨hq L G hg,?_,?_,(div_le_iff₀' hδ).mp h₃,(div_le_iff₀' hδ).mp h₄,?_⟩
  · rw [hg.2.1,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hu]
    exact (mul_le_mul_of_nonneg_left (collarFactor_mono d M hs hg.2.2.2.2)
      (by positivity : 0 ≤ 2 * D₀.C)).trans ((div_le_iff₀' hδ).mp h₁)
  · have hd : polaronR d U ≤ polaronR d U ^ d.toNat := le_self_pow₀ hR (by cases d <;> decide)
    have hp := HubbardSurface.polaronR_pos d hu
    rw [hg.2.1,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hp _)]
    exact (mul_le_mul_of_nonneg_left (band_mono d M hs hg.2.2.2.2) hk).trans
      ((div_le_iff₀' hδ).mp (h₂.trans hd))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs hg.2.2.2.2 _) (by norm_num : (0:ℝ) ≤ 2)) hk).trans
    ((div_le_iff₀' hδ).mp h₅)

end FromZero.Patch
