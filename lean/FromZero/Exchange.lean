-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Circuit
public import ExactHubbard.Assembly
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Obtain locality and covariance by the two-term diagonal identity.
This argument works on the four-site side as well as on larger tori. -/
lemma exchange_regular (U : ℝ) :
    Local (second d L U) ∧ Covariant (second d L U) := by
  have hs := hop_family d L
  have hc : Covariant (hops : Family d L) := covariant_hops
  let A := stepTerm U (hops : Family d L) 0
  let B := stepTerm U (hops : Family d L) 1
  have heq : A - (-1:ℂ) • B = A + B := by simp
  have hl : SupportedFamily (A+B) := heq ▸
    ((hs.term U 0).difference ((hs.term U 1).scale (-1)))
  have ht : Covariant (A+B) := heq ▸
    ((hc.term U 0).diff ((hc.term U 1).scale (-1)))
  rw [← first_two d L U]
  exact ⟨hl.diagonal.locality,ht.diag⟩

lemma core_regular (U : ℝ) (hL : 3 < L) :
    Local (Pair.core d L U) ∧ Covariant (Pair.core d L U) := by
  have hr := restrict_regular (Pair.core_shapes d U) L
  have he := restrict_agrees (Pair.core_agrees (d := d) (L := L) U (by omega))
  have hk : keep (L-1) (Pair.core d L U) = Pair.core d L U := by
    funext S
    rw [keep]
    split
    · rfl
    · exact (Pair.core_zero (by omega)).symm
  rwa [he,hk] at hr

lemma exchange_short {U : ℝ} (hu : 0 < U) (hL : 3 < L) :
    Local (Pair.short d L U) ∧ Hermitian (Pair.short d L U) ∧
    periodic (Pair.short d L U) ∧
    ∀ S, (3 < S.card → Pair.short d L U S = 0) ∧
      onorm (d := d) (Pair.short d L U S) ≤ 8300 * exchangeJ U ∧
      Commute (Pair.short d L U S) (localDoublons S) ∧
      ∀ ψ : Vec d L, localDoublons (d := d) S ψ = 0 →
        localVacancies (d := d) S ψ = 0 → Pair.short d L U S ψ = 0 := by
  obtain ⟨hs,hc⟩ := exchange_regular (d := d) (L := L) U
  obtain ⟨ha,hb⟩ := core_regular (d := d) U hL
  have hl := hs.diff ha
  refine ⟨hl,(second_symm d L U).diff (Pair.core_symm d L U),
    fun t _ => (hc.diff hb) t, fun S => ⟨?_,Pair.short_size hu S,Pair.short_commutes U S,
    fun _ => Pair.short_zero U (hl S).2.1⟩⟩
  intro h
  rw [Pair.short, Pi.sub_apply, Pair.second_zero h, Pair.core_zero (by omega),sub_zero]

lemma total_form (U : ℝ) (T : Family d L) :
    (Potential.mk (Pair.short d L U) T).ham U =
    (U:ℂ) • D d L + total (second d L U) + total T := by
  rw [Potential.ham, Assemble.sum_total,← Assemble.core_total,Pair.short,Assemble.sub_total]
  abel

/-- Charge control for a finite number of local layers. Only a bound on
the weighted site norm of each generator is used here. -/
lemma charge_control {U B : ℝ} (hu : 0 < U) (hb : 0 ≤ B)
    {Y : RotationAt d L} {A : ℕ → Family d L} {n depth : ℕ}
    (hn : n < depth) (hl : ∀ j ≤ n, Layer (A j))
    (hw : ∀ j ≤ n, weight 1 (A j) ≤ B / U)
    (hy : Y.toContinuousLinearEquiv.toContinuousLinearMap = unitaryProduct A n)
    (χ : V d L → ℝ) (Δ : ℝ) (hd : 0 ≤ Δ)
    (h : ∀ x y, (torusGraph d.toNat L).Adj x y → |χ x - χ y| ≤ Δ) :
    onorm (d := d) (conjugate Y (smoothCharge χ) - smoothCharge χ) ≤
      (96*depth*B)/U * Δ * (variationSet χ).card := by
  let T := LinearMap.toContinuousLinearMap (smoothCharge χ)
  let W := Y.toContinuousLinearEquiv.toContinuousLinearMap
  have hnorm : onorm (d := d) (conjugate Y (smoothCharge χ) - smoothCharge χ) ≤
      ‖W*T-T*W‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hys := (W*T-T*W).le_opNorm (Y.symm x)
    rw [Y.symm.norm_map] at hys
    change ‖Y (smoothCharge χ (Y.symm x)) - smoothCharge χ (Y (Y.symm x))‖ ≤ _ at hys
    rw [Y.apply_symm_apply] at hys
    exact hys
  apply hnorm.trans
  unfold W
  rw [hy]
  refine (norm_unitaryProduct_commutator_le (A := A) (n := n)
    (fun j hj S => ((hl j hj).2.1 S).1) T).trans ?_
  let p := 4 * Δ * (24/(1:ℝ)^4 * (B/U) * (variationSet χ).card)
  refine (Finset.sum_le_sum (g := fun _ => p) fun j hj => ?_).trans ?_
  · have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ha := Grad.gradient (A j) (hl j hj').1 (hw j hj') zero_lt_one h hd
    unfold onorm Grad.comm at ha
    rw [map_sub,toCLM_mul,toCLM_mul] at ha
    exact ha
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (show (↑(n+1):ℝ) ≤ depth by exact_mod_cast hn) (by unfold p; positivity)) ?_
    unfold p
    exact le_of_eq (by ring)

end Circuit

end FromZero
