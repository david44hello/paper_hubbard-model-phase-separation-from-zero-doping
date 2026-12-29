-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Pass
public import FromZero.SymmetricOrder
public import FromZero.ShortLayer
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Circuit
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]
    {U κ κ' D₀ M : ℝ} {p : GatePair d L} {F B Q : Family d L}

def applyGate (p : GatePair d L) (F : Family d L) :=
  familySum (corrTerm p.1 F p.2)

def costStep (D₀ M : ℝ) :=
  2*(M+D₀) + 2*D₀*(M+D₀) + M + 2*D₀^2*(M+D₀) + D₀*M

structure Approx (κ U M : ℝ) (F B Q : Family d L) : Prop where
  supp : SupportedFamily F
  size : weight κ F ≤ M
  first : weight κ (F - B) ≤ M/U
  second : weight κ (F - (B+Q)) ≤ M/U^2

lemma costStep_pos (hD : 0 < D₀) (hM : 0 < M) : 0 < costStep D₀ M := by
  unfold costStep
  positivity

lemma costStep_bounds (hD : 0 < D₀) (hM : 0 < M) :
    2*(M+D₀) ≤ costStep D₀ M ∧
    2*D₀*(M+D₀) + M ≤ costStep D₀ M ∧
    2*D₀^2*(M+D₀) + M + D₀*M ≤ costStep D₀ M := by
  unfold costStep
  have hp : 0 ≤ 2*(M+D₀) := by positivity
  have hq : 0 ≤ 2*D₀*(M+D₀) := by positivity
  have hr : 0 ≤ 2*D₀^2*(M+D₀) := by positivity
  have ht : 0 ≤ D₀*M := by positivity
  constructor
  · linarith only [hp,hq,hr,ht,hM]
  constructor <;> linarith only [hp,hq,hr,ht]

lemma power_one (A B : Family d L) (hk : 0 ≤ κ') (hk' : κ' < κ) :
    weight κ' (bracket A B) ≤ (16 * weight κ A / (κ-κ')) * weight κ B := by
  simpa [adPower] using weight_inv_factorial_smul_adPower_le A B hk hk' 1

lemma step_error (p : GatePair d L) (F B Q : Family d L) :
    let E := applyGate p F - (F - p.2 + (bracket p.1 F - (2:ℂ)⁻¹ • bracket p.1 p.2))
    applyGate p F - (B-p.2 + (Q + bracket p.1 B - (2:ℂ)⁻¹ • bracket p.1 p.2)) =
      E + (F - (B+Q)) + bracket p.1 (F-B) := by
  dsimp only
  rw [bracket_diff_right]
  abel

/-- A first-round step tracks the constant coefficient, the first
commutator correction and the error in the same interaction norm. -/
theorem first_step (hu : 0 < U) (hD : 0 < D₀) (hM : 0 < M) (hk : 0 ≤ κ') (hk' : κ' < κ)
    (hsmall : D₀/U ≤ 1/2) (hp : Allowed U p)
    (ha : 16 * weight κ p.1 / (κ-κ') ≤ D₀/U) (hw : weight κ p.2 ≤ D₀)
    (hf : Approx κ U M F B Q) :
    Approx κ' U (costStep D₀ M) (applyGate p F) (B-p.2)
      (Q + bracket p.1 B - (2:ℂ)⁻¹ • bracket p.1 p.2) := by
  have hr := ha.trans hsmall
  have hv := hp.removed.1
  have hb := add_le_add hf.size hw
  have hnn := add_nonneg (weight_nn κ F) (weight_nn κ p.2)
  obtain ⟨h₁,h₂,h₃⟩ := costStep_bounds hD hM
  refine ⟨layer_corr_supported hp.supp hf.supp hv hk hk' hr,
    (layer_corr_weight hp.supp hf.supp hv hk hk' hr).trans
      ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans h₁),?_,?_⟩
  · rw [show applyGate p F - (B-p.2) =
        (applyGate p F - (F-p.2)) + (F-B) by abel]
    refine (weight_add _ _ _).trans ((add_le_add
      (layer_corr_change hp.supp hf.supp hv hk hk' hr)
      ((weight_mono hk'.le _).trans hf.first)).trans ?_)
    refine le_trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ha
      (by norm_num : (0:ℝ) ≤ 2)) hb hnn (by positivity)) le_rfl) ?_
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right h₂ hu.le)
  · rw [step_error]
    have hq := layer_corr_quadratic_remainder hp.supp hf.supp hv hk hk' hr
    have hqr := hq.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (layer_corr_rate_nonneg p.1 hk') ha 2) (by norm_num : (0:ℝ) ≤ 2))
        hb hnn (by positivity))
    have hc := (power_one p.1 (F-B) hk hk').trans
      (mul_le_mul ha hf.first (weight_nn _ _) (by positivity))
    refine (weight_add _ _ _).trans ((add_le_add ((weight_add _ _ _).trans
      (add_le_add hqr ((weight_mono hk'.le _).trans hf.second))) hc).trans ?_)
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right h₃ (sq_nonneg U))

/-- During the second pass the generator is already of order 1/U².
Keeping only the removed interaction incurs a quadratic error. -/
theorem second_step (hu : 0 < U) (hD : 0 < D₀) (hM : 0 < M)
    (hk : 0 ≤ κ') (hk' : κ' < κ)
    (hsmall : D₀/U^2 ≤ 1/2) (hp : Allowed U p)
    (ha : 16 * weight κ p.1 / (κ-κ') ≤ D₀/U^2) (hw : weight κ p.2 ≤ D₀)
    (hs : SupportedFamily F) (hf : weight κ F ≤ M)
    (he : weight κ (F-B) ≤ M/U^2) :
    SupportedFamily (applyGate p F) ∧ weight κ' (applyGate p F) ≤ costStep D₀ M ∧
      weight κ' (applyGate p F - (B-p.2)) ≤ costStep D₀ M/U^2 := by
  have hr := ha.trans hsmall
  have hv := hp.removed.1
  have hb := add_le_add hf hw
  have hnn := add_nonneg (weight_nn κ F) (weight_nn κ p.2)
  obtain ⟨h₁,h₂,_⟩ := costStep_bounds hD hM
  refine ⟨layer_corr_supported hp.supp hs hv hk hk' hr,
    (layer_corr_weight hp.supp hs hv hk hk' hr).trans
      ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans h₁),?_⟩
  rw [show applyGate p F - (B-p.2) =
      (applyGate p F - (F-p.2)) + (F-B) by abel]
  refine (weight_add _ _ _).trans ((add_le_add
    (layer_corr_change hp.supp hs hv hk hk' hr)
    ((weight_mono hk'.le _).trans he)).trans ?_)
  refine le_trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0:ℝ) ≤ 2)) hb hnn (by positivity)) le_rfl) ?_
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right h₂ (sq_nonneg U))

end FromZero.Circuit
