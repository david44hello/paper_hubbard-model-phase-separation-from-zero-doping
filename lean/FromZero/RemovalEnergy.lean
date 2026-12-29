-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RemovalList
public import FromZero.MaskedEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
open scoped InnerProductSpace
variable {d : Dim} {L h : ℕ} [NeZero L] {s : Seeds (V d L)} {ψ : Vec d L}

def trial (s : Seeds (V d L)) (ψ : Vec d L) (S : SetOfSites d L) :=
  removeSites (d := d) S (masked (d := d) s ψ S)

def shift (s : Seeds (V d L)) (ψ : Vec d L) (A : Op d L) :=
  (∑ S, expect A (trial (d := d) s ψ S)) - expect A ψ

def stoppedMean (s : Seeds (V d L)) (ψ : Vec d L) :=
  avg (d := d) ψ (fun X => stopped (law (d := d) s) (defects (d := d) X))

def interactions (Z : Potential d L) (U : ℝ) : Op d L :=
  total (Z.short + Z.tail) + ((1:ℂ)/2) •
    ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
      bondHopD (d := d) x y - (exchangeJ U : ℂ) • singletOp x y else 0

lemma trial_mass (hs : s.bounded) (ψ : Vec d L) (S : SetOfSites d L) :
    ‖trial (d := d) s ψ S‖^2 = ‖masked (d := d) s ψ S‖^2 :=
  remove_mass S _ (masked_supported hs ψ S)

theorem trial_lower (hs : s.bounded) (A : Op d L) (ψ : Vec d L) :
    groundEnergy A ⊤ * ‖ψ‖^2 ≤ ∑ S, expect A (trial (d := d) s ψ S) := by
  rw [← masked_mass hs ψ,Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [← trial_mass hs]
  exact lower_homogeneous A Submodule.mem_top

lemma shift_add (s : Seeds (V d L)) (ψ : Vec d L) (A B : Op d L) :
    shift (d := d) s ψ (A+B) = shift (d := d) s ψ A + shift (d := d) s ψ B := by
  simp only [shift,expect,LinearMap.add_apply,inner_add_right,Complex.add_re,Finset.sum_add_distrib]
  ring

lemma shift_scale (s : Seeds (V d L)) (ψ : Vec d L) (r : ℝ) (A : Op d L) :
    shift (d := d) s ψ ((r:ℂ) • A) = r * shift (d := d) s ψ A := by
  simp only [shift,expect,LinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,← Finset.mul_sum,mul_sub]

lemma shift_sum (s : Seeds (V d L)) (ψ : Vec d L) {ι : Type} (D : Finset ι)
    (A : ι → Op d L) :
    shift (d := d) s ψ (∑ i ∈ D, A i) = ∑ i ∈ D, shift (d := d) s ψ (A i) := by
  simp only [shift,expect,LinearMap.sum_apply,inner_sum,Complex.re_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

lemma shift_D (hs : s.bounded) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    shift (d := d) s ψ (D d L) = -stoppedMean (d := d) s ψ := by
  unfold shift trial stoppedMean
  simp_rw [remove_number _ _ (masked_supported hs ψ _)]
  rw [Finset.sum_sub_distrib,masked_D hs,masked_gain hs hh hψ]
  ring

lemma shift_charge (hs : s.bounded) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    shift (d := d) s ψ (chargeOp (d := d) Finset.univ) = stoppedMean (d := d) s ψ := by
  unfold shift trial stoppedMean
  simp_rw [remove_charge _ _ (masked_supported hs ψ _)]
  rw [Finset.sum_add_distrib,masked_charge hs,masked_gain hs hh hψ]
  ring

/-- The diagonal part of the exact tilted operator pays the full mean
number of removed doublons. The remaining term involves only the
local interactions, without any volume error. -/
theorem removal_energy (hs : s.bounded) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (Z : Potential d L) (U μ : ℝ) :
    (U - 2*d.toReal + μ / polaronR d U ^ 2) * stoppedMean (d := d) s ψ ≤
      expect (tilted Z U μ) ψ - groundEnergy (tilted Z U μ) ⊤ * ‖ψ‖^2 +
        shift (d := d) s ψ (interactions Z U) := by
  have he : shift (d := d) s ψ (tilted Z U μ) =
      U * (-stoppedMean (d := d) s ψ) + shift (d := d) s ψ (interactions Z U) +
      (2*d.toReal - μ / polaronR d U ^ 2) * stoppedMean (d := d) s ψ := by
    rw [tilted,Potential.ham,add_assoc ((U:ℂ) • D d L),shift_add,shift_add,
      shift_scale,shift_scale,shift_D hs hh hψ,shift_charge hs hh hψ]
    rfl
  rw [shift] at he
  linarith only [he,trial_lower hs (tilted Z U μ) ψ]

end FromZero.Clean
