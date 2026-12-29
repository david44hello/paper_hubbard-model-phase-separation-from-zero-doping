-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BoxOperator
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

open Leaf Coherent Restore
variable {D₀ : Setup} {b m p η : ℝ} {I J : SetOfSites d L} {Ξ : Ensemble d L}

structure TrialData (D₀ : Setup) (Z : Potential d L) (U m p : ℝ) : Prop where
  applies : Applies D₀ U Z
  close : |background d U - exchangeDensity d.toNat| ≤ D₀.C/U
  floor : ∀ f : Ensemble d L, -p * volume d U L ≤ box Z U m f Finset.univ

lemma trial_data (d : Dim) (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) :
    ∀ᶠ U : ℝ in atTop, ∀ m : ℝ, supportAt d U b m → ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies (setupFor d) U Z →
        TrialData (setupFor d) Z U m (Leaf.pressure d U b m + η) := by
  filter_upwards [initial_bounds d,initial_exists d,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4*d.toReal),setup_available d,
    eventually_ge_atTop (4 * ExactHubbard.Leaf.pairConst d),
    eventually_ge_atTop (4 * localRate d (setupFor d).C₀)] with U hμ hi hu hU ha hp hs
  intro m hm η hη
  have hm₀ := hμ.1.1.trans (price_bounds hu hb hi hm).2.2
  filter_upwards [dense_floor (D₀ := setupFor d) hu hU hm₀ hm hη] with L hf
  intro inst Z hz
  exact ⟨hz,exchange_close hu ha hp hs,hf Z hz⟩

def adjusted (d : Dim) (D₀ : Setup) (U m : ℝ) :=
  m - localRate d D₀.C₀ / polaronR d U ^ d.toNat

def trialMargin (D₀ : Setup) (U p : ℝ) (I J : SetOfSites d L) :=
  -p * volume d U L - localRate d D₀.C₀ / polaronR d U ^ d.toNat * edgeSize (d := d) I J -
    2 * (D₀.C/U) * regionVol (d := d) U (I ∪ J)ᶜ

lemma trial_lower (h : TrialData D₀ Z U m p) (hg : Gap (d := d) I J)
    (hc : ∀ x ∉ I ∪ J, Ξ.avg (doubleOp x) = 0) :
    trialMargin D₀ U p I J ≤ box Z U m Ξ I + box Z U m Ξ J +
      Coherent.layerEnergy Ξ U (exchangeDensity d.toNat) (adjusted d D₀ U m) (I ∪ J)ᶜ := by
  let A := (I ∪ J)ᶜ
  have hz := h.applies.2.2.1
  have hu : 0 < U := by linarith only [D₀.hu,h.applies.1]
  have hL : 3 ≤ L :=
    (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) h.applies.2.1)
  have hR := HubbardSurface.polaronR_pos d hu
  have hv : 0 ≤ regionVol (d := d) U A := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK := div_nonneg (show 0 ≤ localRate d D₀.C₀ from
    mul_nonneg (Nat.cast_nonneg _) D₀.hc.le) (pow_pos hR d.toNat).le
  have h₀ := h.floor Ξ
  rw [box_total hz hu hL,split_layer hz hu hL hg,Patch.layerEnergy,
    atom_layer _ _ _ _ (fun x hx => hc x (Finset.mem_compl.mp hx))] at h₀
  have h₁ := (abs_le.mp (touches_bound hz hu D₀.hc
    (Finset.Subset.refl (expandTwo (d := d) A)) Ξ)).2
  have h₂ := mul_le_mul_of_nonneg_left (layer_count Ξ hc) hK
  simp only [Join.count_eq] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp h.close).2 hv
  dsimp only [A,count] at h₁ h₃
  unfold trialMargin Coherent.layerEnergy adjusted
  linarith only [h₀,h₁,h₂,h₃]

end FromZero.Patch
