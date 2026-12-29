-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RegisterBand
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

open Labels Leaf ExactHubbard.Coherent WeakExchange.Absorb
variable {n k : ℕ} {R : Recorded d L n} {gauge : TJConf (V d L) → ℝ}
    {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c τ : ℝ}
    {a : V d L} {C₂ m δ : ℝ}

theorem hot_gain (d : Dim) {C₀ : ℝ} (hc : 1 ≤ C₀) :
    ∃ C₂ : ℝ, C₀ ≤ C₂ ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ U : ℝ in atTop,
      ∀ {L n k r : ℕ} [NeZero L] {G : Layout d L} {t : G.Record}
      {gauge : TJConf (V d L) → ℝ} {ψ : Vec d L} {R : Recorded d L n}
      {b c : ℝ} {A : SetOfSites d L},
      standard G U → b ∈ Set.Ioo (0:ℝ) (1/8) → t ∈ leaves G →
      k ≤ torusSites d L → ψ ∈ sectorH d L k → Supported G U b c t ψ → ∀ hn : ‖ψ‖ = 1,
      (filled A (pureState (d := d) ψ hn)).RecordedBy R →
      IsLocalGauge (torusGraph d.toNat L) gauge → 10 ≤ r → r+10 ≤ G.M →
      let Y := family R gauge
      let P := polaronR d U
      let w := psiTildeHot G.q (Heat.hotCore d L G.q G.M P C₂ (phase G t) Y r)
      hotPrice G t r U C₂ Y ≤
        Outside.weightedKinetic d P w Y - mZero d U * Outside.weightedOccupation w Y +
          δ * pairs G U t ψ := by
  let B := kappaConst d + 1
  have hB : 0 ≤ B := by have := Sec1.kappaConst_pos d; unfold B; positivity
  obtain ⟨C₂,R₀,h₂,h₀,h⟩ := Heat.kinetic_gain d hB hc
  have hr : Tendsto (polaronR d) atTop atTop := by
    have ht := (FixedU.size_large d).comp FixedU.small_exchange
    exact ht.congr fun U => by simp [Function.comp_apply,show 4 / exchangeJ U = U from exchange_of_inverse U]
  refine ⟨C₂,h₂,?_⟩
  intro δ hδ
  filter_upwards [initial_bounds d,eventually_gt_atTop (0:ℝ),hr.eventually_ge_atTop R₀,
    eventually_ge_atTop (B * (5:ℝ)^d.toNat * 4 / δ)] with U hμ hu hR hU
  intro L n k r inst G t gauge ψ R b c A hg hb ht hk hψ hs hn he hG h₁ hm Y P w
  have hp := Nat.le_of_dvd (NeZero.pos L) hg.1
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hsize : 1 ≤ width d (exchangeJ U) G.q := (width_eq G U).symm ▸ hg.2.2.2.1
  have hcap (a) (ha : a ∈ corners d L G.q)
      (hx : withinDist d L G.q (phase G t) (r-3) a)
      (hy : ¬withinDist d L G.q (phase G t) (r-8) a) :=
    register_cap hu hg hb ht hk hψ hs hn he hG h₁ hm ⟨ha,hx,hy⟩
  have hkin := h (by omega : 3 ≤ L) h₁ hm G.grid hj hμ.1.2
    (by rwa [show 4 / exchangeJ U = U from exchange_of_inverse U]) hsize (u := phase G t) (f := Y)
    (bandExtra_nn hk hψ t) (by rw [width_eq]; exact hcap)
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hkin
  refine hkin.trans (add_le_add le_rfl ?_)
  have he' := bandExtra_sum hk hψ (hot_corners t r P C₂ Y) t
  refine (mul_le_mul_of_nonneg_left he' hB).trans ?_
  have hsel := avg_nonnegative ψ (selected_nn (collar G t))
  have hs' : 1 ≤ polaronR d U ^ 2 := one_le_pow₀ (h₀.trans hR)
  have hvol := le_mul_of_one_le_left hu.le hs'
  have hc' := (div_le_iff₀' hδ).mp (hU.trans hvol)
  unfold pairs
  linarith only [mul_le_mul_of_nonneg_right hc' hsel]

end FromZero.Patch
