-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CubicAllowance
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

lemma hot_price_nn (U C₂ : ℝ) {ι : Type} [Fintype ι] (F : Heat.Family ι .d3 L)
    (G : Layout .d3 L) (t : G.Record) (r : ℕ) :
    0 ≤ hotPrice G t r U C₂ F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Heat.fiveEnergy_nonneg ..)

theorem pay_layer {P₁ Q a e : ℝ} (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ Labels.leaves G)
    (hh : h ≤ torusSites .d3 L) (hψ : ψ ∈ sectorH .d3 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hP : (filled A (pureState (d := .d3) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 3 L) g)
    (hocc : ∀ z ∈ corners .d3 L G.q, occupation .d3 (enlarged .d3 L G.q z) (family P₀ g) ≤
      1 * Heat.fiveEnergy .d3 (polaronR .d3 U) G.q (family P₀ g) z +
        C * ((G.q:ℝ)/polaronR .d3 U)^3 * nsq (family P₀ g))
    (hsp : LayerSpend G.M (G.scale U 0) U (polaronR .d3 U) P₁ Q (hotFactor .d3 C C₂) a e) :
    let f := filled A (pureState (d := .d3) ψ hn)
    let F := family P₀ g
    P₁ * regionCost G t U ψ hn f +
      Q * f.avg (localVacancies ((changesAt G t r U C₂ F).biUnion (cube G.q))) ≤
    a * area G U t ψ + e * (pairs G U t ψ + path G U b c t ψ) + hotPrice G t r U C₂ F / 2 := by
  intro f F
  have h₁ := region_cost hu hg hb ht hh hψ hs hn A
  have h₂' := changes_cost hu hg hb ht hh hψ hs hn hr hm h₂ hP hG hocc
  exact combine_costs hsp (avg_nonnegative ψ fun _ => pay_nonnegative G hu t _ _)
    (avg_nonnegative ψ (selected_nn (collar G t))) (avg_nonnegative ψ (J_nonnegative G hu b c t))
    (hot_price_nn U C₂ F G t r) h₁ h₂'

end FromZero.Patch
