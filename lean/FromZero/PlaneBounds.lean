-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneCosts
public import FromZero.PlaneRecord
public import FromZero.EarningWeight
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Restore Coherent CellSurface Absorb
open ExactHubbard.Layout (weightFactor earningFactor)
variable {L n r h : ℕ} [NeZero L] {G : Layout .d2 L}
    {t : G.Record} {P₀ : Recorded .d2 L n}
    {C C₂ b w U c : ℝ}
    {ψ : Vec .d2 L} {g : TJConf (V .d2 L) → ℝ}
    {A I : Region .d2 L} {u : Draw .d2 G.q} {π : Law (Region .d2 L)}

def planeWall (M : ℕ) := 24 * rhoStarConst .d2 * ((2*M+1:ℕ):ℝ)^2 +
  4 * rhoStarConst .d2 * (1 + 3 * earningFactor .d2 M)

lemma layer_weight_sum (hu : 0 < U) (hg : standard G U) (hn : ‖ψ‖ = 1)
    (hP : (filled A (pureState (d := .d2) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 2 L) g) (t : G.Record) :
    (∑ i, G.layerWeight t U (coord (family P₀ g) i)) ≤
      weightFactor * squareCost G t U ψ (filled A (pureState (d := .d2) ψ hn)) := by
  unfold Layout.layerWeight
  rw [← Finset.mul_sum,sum_weight]
  have he := active_mass hu (Finset.Subset.refl (nearCubes G t)) hP hG
  exact mul_le_mul_of_nonneg_left (he.trans (add_le_add
    (near_count hu hg hn (Finset.Subset.refl (nearCubes G t))) le_rfl)) Layout.weightFactor_pos.le

lemma changed_total (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ Labels.leaves G) (hh : h ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L h)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (h₂ : 0 < C₂)
    (hP : (filled A (pureState (d := .d2) ψ hn)).RecordedBy P₀)
    (hG : IsLocalGauge (torusGraph 2 L) g)
    (hocc : ∀ z ∈ corners .d2 L G.q, occupation .d2 (enlarged .d2 L G.q z) (family P₀ g) ≤
      1 * Heat.fiveEnergy .d2 (polaronR .d2 U) G.q (family P₀ g) z +
        C * ((G.q:ℝ)/polaronR .d2 U)^2 * nsq (family P₀ g)) :
    let s := G.scale U 0
    let R := polaronR .d2 U
    let Y := family P₀ g
    let T := changesAt G t r U C₂ Y
    let E := G.earning t r R C₂ Y
    (∑ i, G.changedWeight R T E (coord Y i)) ≤
      (planeWall G.M * s^2 * avg (d := .d2) ψ (P G U t) +
      112 * avg (d := .d2) ψ (selected (collar G t)) +
      2 * s^4 * avg (d := .d2) ψ (Jcost G U b c t) +
      hotFactor .d2 C C₂ * hotPrice G t r U C₂ Y) / s^2 := by
  intro s R Y T E
  have h₁ := square_changes hu hg hb ht hh hψ hs hn hr hm h₂ hP hG hocc
  have h₂' := G.earn_weight (R := R) (C₂ := C₂) hu hg hb ht hh hψ hs hn hm Y A
  let f := filled A (pureState (d := .d2) ψ hn)
  have ho (I) : (∑ i, occupation .d2 I (coord Y i)) = f.avg (localVacancies I) :=
    register_occupation hP hG I
  unfold Layout.changedWeight
  rw [← Finset.sum_div,Finset.sum_add_distrib,ho,ho,← show s = (G.q:ℝ)/R by
    simp [s,R,Layout.scale,Layout.sideAt,G.base]]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simp only [f,T,E,Y,s,R,planeWall,nearRate,bandSize,Dim.toNat] at h₁ h₂' ⊢
  linarith only [h₁,h₂']

end FromZero.Patch
