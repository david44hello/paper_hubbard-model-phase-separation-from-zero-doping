-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneArea
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
variable {L n r h : ℕ} [NeZero L] {G : Layout .d2 L}
    {t : G.Record} {P₀ : Recorded .d2 L n}
    {C C₂ b w U c : ℝ}
    {ψ : Vec .d2 L} {g : TJConf (V .d2 L) → ℝ}
    {A I : Region .d2 L} {u : Draw .d2 G.q} {π : Law (Region .d2 L)}

def squareCost (G : Layout .d2 L) (t : G.Record) (U : ℝ) (ψ : Vec .d2 L) (f : Ensemble .d2 L) :=
  planeRegion G.M (G.scale U 0) * avg (d := .d2) ψ (P G U t) +
    f.avg (localVacancies (collar G t)) / (rhoStarConst .d2 * G.scale U 0 ^ 2)

def squareRate (M : ℕ) (s : ℝ) :=
  planeRegion M s + bandCost .d2 M s / (rhoStarConst .d2 * s^2)

lemma square_cost (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ Labels.leaves G) (hh : h ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1) (A : Region .d2 L) :
    let s := G.scale U 0
    let f := filled A (pureState (d := .d2) ψ hn)
    squareCost G t U ψ f ≤ squareRate G.M s * avg (d := .d2) ψ (P G U t) +
      4 / (rhoStarConst .d2 * s^2) * avg (d := .d2) ψ (selected (collar G t)) +
      2 * s^4 / (rhoStarConst .d2 * s^2) * avg (d := .d2) ψ (Jcost G U b c t) := by
  intro s f
  have hp := mul_pos (Sec1.rhoStarConst_pos .d2) (pow_pos (unit_volume_pos G hu 0) 2)
  have he := (vacancy_upper A (collar G t) hn).trans (collar_defect_avg hu hg hb ht hh hψ hs)
  have hb' := div_le_div_of_nonneg_right he hp.le
  simp only [squareCost,squareRate,planeRegion,s,f,Dim.toNat,div_eq_mul_inv] at hb' ⊢
  linarith only [hb']

lemma square_changes (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ Labels.leaves G) (hh : h ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hP : (filled A (pureState (d := .d2) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 2 L) g)
    (hocc : ∀ z ∈ corners .d2 L G.q, occupation .d2 (enlarged .d2 L G.q z) (family P₀ g) ≤
      1 * Heat.fiveEnergy .d2 (polaronR .d2 U) G.q (family P₀ g) z +
        C * ((G.q:ℝ)/polaronR .d2 U)^2 * nsq (family P₀ g)) :
    let s := G.scale U 0
    let f := filled A (pureState (d := .d2) ψ hn)
    let Y := family P₀ g
    f.avg (localVacancies ((changesAt G t r U C₂ Y).biUnion (cube G.q))) ≤
      bandSize G U * avg (d := .d2) ψ (P G U t) +
      108 * avg (d := .d2) ψ (selected (collar G t)) +
      2 * s^4 * avg (d := .d2) ψ (Jcost G U b c t) +
      hotFactor .d2 C C₂ * hotPrice G t r U C₂ Y := by
  intro s f Y
  have h₁ := surfaces hu hg hb ht hh hψ hs hn hr hm A
  have h₂' := hot_volume (C := C) hu hg hb ht hh hψ hs hn hP hG hr hm h₂ hocc
  rw [changesAt,Finset.union_biUnion]
  refine (vacancy_union _ _ _).trans ?_
  norm_num [f,s,Y,Dim.toNat] at h₁ h₂' ⊢
  linarith only [h₁,h₂']

end FromZero.Patch
