-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HighPhysical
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

open Coherent Restore FixedU.Marginal
variable {D₀ : Setup} {m p b η δ ξ H : ℝ} {n : ℕ}
    {P₀ : Recorded d L n} {g₀ : TJConf (V d L) → ℝ}

structure ReferenceScales (d : Dim) (D₀ : Setup) (U m b t : ℝ) : Prop where
  large : 300000 ≤ U
  radius : 1 ≤ polaronR d U
  slope : m ∈ Set.Icc (0:ℝ) (kappaConst d + 1)
  small : m ≤ polaronR d U ^ 2
  near : |m-kappaConst d| ≤ t
  price : Leaf.pressure d U b m ∈ Set.Icc (0:ℝ) t
  error : projectionLoss d D₀ U ≤ t
  tail : D₀.C/U ≤ t
  double : 4 * highMoment d D₀ / U ≤ min 1 (b * rhoStarConst d)
  adjusted_near : |adjusted d D₀ U m - kappaConst d| ≤ t

lemma reference_scales (d : Dim) (D₀ : Setup) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ U : ℝ in atTop, ∀ m, supportAt d U b m → ReferenceScales d D₀ U m b t := by
  have hρ := Sec1.rhoStarConst_pos d
  have hb' := hb.1
  let a := min 1 t / 4
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : 4*a ≤ 1 := by unfold a; linarith only [min_le_left (1:ℝ) t]
  have ha₂ : 4*a ≤ t := by unfold a; linarith only [min_le_right (1:ℝ) t]
  have hr := radius_tends d
  have hp := (tendsto_pow_atTop (n := d.toNat) (by cases d <;> decide)).comp hr
  have hl : Tendsto (fun U : ℝ => localRate d D₀.C₀ / polaronR d U ^ d.toNat)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  have hD : Tendsto (fun U : ℝ => 4 * highMoment d D₀ / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hC : Tendsto (fun U : ℝ => D₀.C/U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (300000:ℝ),radius_large d,
    ((tendsto_pow_atTop (n := 2) (by decide)).comp hr).eventually_ge_atTop (kappaConst d+1),
    (Metric.tendsto_nhds.mp (Leaf.initial_limit d) a ha),Leaf.initial_bounds d,
    Leaf.support_small d hb ha,(projection_limit d D₀).eventually (ge_mem_nhds ht),
    hD.eventually (ge_mem_nhds (by positivity : 0 < min 1 (b*rhoStarConst d))),
    hC.eventually (ge_mem_nhds ht),hl.eventually (ge_mem_nhds ha)]
    with U hu hr' hr₂ hm₀ hi hs he hd hc hshift
  intro m hm
  rw [Real.dist_eq,abs_lt] at hm₀
  obtain ⟨⟨hh,hk⟩,hP,hP'⟩ := hs m hm
  have hN : 0 ≤ m := hi.1.1.trans (sub_nonneg.mp hh)
  have hM : m ≤ kappaConst d+1 := by linarith only [hk,hm₀.2,ha₁,ha]
  refine ⟨hu,hr',⟨hN,hM⟩,hM.trans hr₂,?_,⟨hP,?_⟩,he,hc,hd,?_⟩
  · rw [abs_le]; constructor <;> linarith only [hh,hk,hm₀.1,hm₀.2,ha₂,ha]
  · exact hP'.trans ((mul_le_of_le_one_right ha.le (Sec1.rhoStar_lt_one d).le).trans
      (by linarith only [ha₂,ha]))
  have hn := div_nonneg (rate_nn d D₀) (pow_nonneg (zero_le_one.trans hr') d.toNat)
  rw [adjusted,abs_le]
  constructor <;> linarith only [hh,hk,hm₀.1,hm₀.2,ha₂,ha,hn,hshift]

end FromZero.Patch
