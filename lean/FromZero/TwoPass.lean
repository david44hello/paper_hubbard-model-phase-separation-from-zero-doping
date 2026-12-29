-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PassIterate
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Circuit
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ}

/-- Split the first generator evenly across forward and reversed passes.
The second-order commutators then coincide with the unsplit correction. -/
def halfHops (d : Dim) (L : ℕ) [NeZero L] : Family d L :=
  (2:ℂ)⁻¹ • (hops : Family d L)

lemma half_regular (d : Dim) (L : ℕ) [NeZero L] :
    Regular (halfHops d L) ∧ boundedSize 3 (halfHops d L) := by
  have h := regular_hops d L
  have he := h.symm.real (2:ℝ)⁻¹
  push_cast at he
  refine ⟨⟨h.support.scale _,he,h.trans.scale _⟩,fun S hs => ?_⟩
  rw [halfHops,Pi.smul_apply,(zero_large (by omega : 2 < S.card)).2,smul_zero]

lemma half_high (d : Dim) (L : ℕ) [NeZero L] :
    high (halfHops d L) = (2:ℂ)⁻¹ • high (hops : Family d L) := by
  rw [high,high,halfHops,map_smul,smul_sub]

lemma half_generator (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    generator U (halfHops d L) = (2:ℂ)⁻¹ • generator U (hops : Family d L) := by
  funext S
  rw [generator,Pi.smul_apply,generator,halfHops,Pi.smul_apply,inverseD_smul,smul_comm]

lemma half_weight (d : Dim) (L : ℕ) [NeZero L] :
    weight 2 (high (halfHops d L)) ≤ hopCap d := by
  rw [half_high]
  refine (weight_scale _ _ _).trans ?_
  rw [norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [high_bound 2 (hops : Family d L),hops_weight d L]

def roundOne (d : Dim) (hL : 4 ∣ L) (U : ℝ) :=
  let p := pass hL U (halfHops d L)
  p ++ p.reverse

def roundTwo (d : Dim) (hL : 4 ∣ L) (U : ℝ) :=
  pass hL U (firstCorrected d L U)

lemma first_length (hL : 4 ∣ L) (U : ℝ) :
    (roundOne d hL U).length = 2*colorCount d := by
  simp [roundOne,pass_length,two_mul]

lemma second_length (hL : 4 ∣ L) (U : ℝ) :
    (roundTwo d hL U).length = colorCount d := pass_length _ _ _

theorem first_model (hL : 4 ∣ L) (U : ℝ) :
    firstOrder (roundOne d hL U) (hops,0) =
      (stepTerm U (hops : Family d L) 0, stepTerm U (hops : Family d L) 1) := by
  let p := pass hL U (halfHops d L)
  have h : (roundOne d hL U).reverse = roundOne d hL U := by simp [roundOne]
  obtain ⟨ha,hv⟩ := pass_sum hL U (halfHops d L)
  change sumA p = _ at ha
  change sumV p = _ at hv
  have h₁ : sumA (roundOne d hL U) = generator U (hops : Family d L) := by
    change sumA (p ++ p.reverse) = _
    rw [sumA_append,sumA_reverse,ha,half_generator,← two_smul ℂ,
      smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have h₂ : sumV (roundOne d hL U) = high (hops : Family d L) := by
    change sumV (p ++ p.reverse) = _
    rw [sumV_append,sumV_reverse,hv,half_high,← two_smul ℂ,
      smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  simpa only [zero_add] using firstOrder_palindrome_stepTerm h U hops 0 h₁ h₂

theorem second_model (hL : 4 ∣ L) (U : ℝ) :
    firstCorrected d L U - sumV (roundTwo d hL U) = second d L U := by
  have h : sumV (roundTwo d hL U) = high (firstCorrected d L U) :=
    (pass_sum hL U _).2
  rw [h,high,sub_sub_cancel,firstCorrected_diag]

lemma first_piece (hL : 4 ∣ L) (hu : 0 < U) {p : GatePair d L}
    (hp : p ∈ roundOne d hL U) :
    Allowed U p ∧ weight 2 p.1 ≤ 2/U * hopCap d ∧ weight 2 p.2 ≤ hopCap d := by
  have hm : p ∈ pass hL U (halfHops d L) := by simpa [roundOne] using hp
  obtain ⟨h,hb⟩ := half_regular d L
  obtain ⟨ha,hw⟩ := pass_valid hu h hb hm
  exact ⟨ha,(hw 2).1.trans (mul_le_mul_of_nonneg_left (half_weight d L) (by positivity)),
    (hw 2).2.trans (half_weight d L)⟩

lemma second_piece (hL : 4 ∣ L) (hu : 0 < U) {p : GatePair d L}
    (hp : p ∈ roundTwo d hL U) :
    Allowed U p ∧ weight 1 p.1 ≤ 2/U * (shortLayerCap d/U) ∧ weight 1 p.2 ≤ shortLayerCap d/U := by
  have hz : boundedSize 3 (firstCorrected d L U) := fun _ h => firstCorrected_zero _ h
  obtain ⟨ha,hw⟩ := pass_valid hu (firstCorrected_regular U) hz hp
  have hb := firstCorrected_high_weight (d := d) (L := L) hu
  exact ⟨ha,(hw 1).1.trans (mul_le_mul_of_nonneg_left hb (by positivity)),(hw 1).2.trans hb⟩

end FromZero.Circuit
