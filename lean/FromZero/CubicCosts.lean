-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CubicArea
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

def regionRate (M : ℕ) (s : ℝ) :=
  regionFactor M s + bandCost .d3 M s / (rhoStarConst .d3 * s^3)

lemma region_cost (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ Labels.leaves G) (hh : h ≤ torusSites .d3 L) (hψ : ψ ∈ sectorH .d3 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1) (A : Region .d3 L) :
    let s := G.scale U 0
    let f := filled A (pureState (d := .d3) ψ hn)
    regionCost G t U ψ hn f ≤ regionRate G.M s * avg (d := .d3) ψ (P G U t) +
      4 / (rhoStarConst .d3 * s^3) * avg (d := .d3) ψ (selected (collar G t)) +
      2 * s^5 / (rhoStarConst .d3 * s^3) * avg (d := .d3) ψ (Jcost G U b c t) := by
  intro s f
  have hp := mul_pos (Sec1.rhoStarConst_pos .d3) (pow_pos (unit_volume_pos G hu 0) 3)
  have he := (vacancy_upper A (collar G t) hn).trans (collar_defect_avg hu hg hb ht hh hψ hs)
  have hb' := div_le_div_of_nonneg_right he hp.le
  simp only [regionCost,regionRate,regionFactor,s,f,Dim.toNat,div_eq_mul_inv] at hb' ⊢
  linarith only [hb']

lemma changes_cost (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ Labels.leaves G) (hh : h ≤ torusSites .d3 L) (hψ : ψ ∈ sectorH .d3 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hP : (filled A (pureState (d := .d3) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 3 L) g)
    (hocc : ∀ z ∈ corners .d3 L G.q, occupation .d3 (enlarged .d3 L G.q z) (family P₀ g) ≤
      1 * Heat.fiveEnergy .d3 (polaronR .d3 U) G.q (family P₀ g) z +
        C * ((G.q:ℝ)/polaronR .d3 U)^3 * nsq (family P₀ g)) :
    let s := G.scale U 0
    let f := filled A (pureState (d := .d3) ψ hn)
    let Y := family P₀ g
    f.avg (localVacancies ((changesAt G t r U C₂ Y).biUnion (cube G.q))) ≤
      bandSize G U * avg (d := .d3) ψ (P G U t) +
      508 * avg (d := .d3) ψ (selected (collar G t)) +
      2 * s^5 * avg (d := .d3) ψ (Jcost G U b c t) +
      hotFactor .d3 C C₂ * hotPrice G t r U C₂ Y := by
  intro s f Y
  have h₁ := surfaces hu hg hb ht hh hψ hs hn hr hm A
  have h₂' := hot_volume (C := C) hu hg hb ht hh hψ hs hn hP hG hr hm h₂ hocc
  rw [changesAt,Finset.union_biUnion]
  refine (vacancy_union _ _ _).trans ?_
  norm_num [f,s,Y,Dim.toNat] at h₁ h₂' ⊢
  linarith only [h₁,h₂']

end FromZero.Patch
