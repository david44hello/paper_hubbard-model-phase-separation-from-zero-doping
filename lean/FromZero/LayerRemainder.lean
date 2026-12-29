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
variable {A B V₀ : Family d L} {κ κ' : ℝ}

/-- Each coefficient of the corrected Lie series is supported. -/
lemma layer_corrTerm_supported (ha : SupportedFamily A) (hb : SupportedFamily B)
    (hv : SupportedFamily V₀) (k : ℕ) :
    SupportedFamily (corrTerm A B V₀ k) :=
  ((ha.power hb k).scale ((k.factorial:ℂ)⁻¹)).difference
    ((ha.power hv k).scale (((k+1).factorial:ℂ)⁻¹))

/-- Both factorial coefficients are real, so a skew generator preserves
Hermiticity at every order of the corrected series. -/
lemma layer_corrTerm_hermitian (hA : ∀ S, LinearMap.adjoint (A S) = -(A S))
    (hB : Hermitian B) (hV : Hermitian V₀) (k : ℕ) :
    Hermitian (corrTerm A B V₀ k) := by
  have h := (Hermitian.power hA hB k).real (k.factorial:ℝ)⁻¹
  have h' := (Hermitian.power hA hV k).real ((k+1).factorial:ℝ)⁻¹
  push_cast at h h'
  exact h.diff h'

lemma layer_corr_rate_nonneg (A : Family d L) (hκ : κ' < κ) :
    0 ≤ 16 * weight κ A / (κ-κ') :=
  div_nonneg (mul_nonneg (by norm_num) (weight_nn _ _)) (sub_nonneg.mpr hκ.le)

/-- A common geometric majorant for the two commutator series.
The shifted factorial in the correction only decreases its weight. -/
lemma layer_corrTerm_weight (A B V₀ : Family d L) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (k : ℕ) :
    weight κ' (corrTerm A B V₀ k) ≤
      (16 * weight κ A / (κ-κ'))^k * (weight κ B + weight κ V₀) := by
  unfold corrTerm
  rw [mul_add]
  apply (weight_diff κ' _ _).trans
  exact add_le_add (weight_inv_factorial_smul_adPower_le A B hκ' hκ k)
    ((shifted_weight (κ := κ') (adPower A V₀ k) k).trans
      (weight_inv_factorial_smul_adPower_le A V₀ hκ' hκ k))

variable (ha : SupportedFamily A) (hb : SupportedFamily B) (hv : SupportedFamily V₀)
variable (hκ' : 0 ≤ κ') (hκ : κ' < κ) (hr : 16 * weight κ A / (κ-κ') ≤ 1/2)
include ha hb hv hκ' hκ hr

/-- Convergence of the actual corrected family series of one layer. -/
theorem layer_corr_sums :
    SumsTo (corrTerm A B V₀) (familySum (corrTerm A B V₀)) := by
  have hs := summable_geometric_of_lt_one (layer_corr_rate_nonneg A hκ)
    (hr.trans_lt (by norm_num : (1:ℝ)/2 < 1))
  exact series_of_bound hκ'
    (fun k => (layer_corrTerm_supported ha hb hv k).locality.zero)
    (hs.mul_right (weight κ B + weight κ V₀))
    (layer_corrTerm_weight A B V₀ hκ' hκ)

theorem layer_corr_supported :
    SupportedFamily (familySum (corrTerm A B V₀)) :=
  SupportedFamily.hasSum (layer_corrTerm_supported ha hb hv)
    (layer_corr_sums ha hb hv hκ' hκ hr)

theorem layer_corr_hermitian (hA : ∀ S, LinearMap.adjoint (A S) = -(A S))
    (hB : Hermitian B) (hV : Hermitian V₀) :
    Hermitian (familySum (corrTerm A B V₀)) :=
  (layer_corr_sums ha hb hv hκ' hκ hr).hermitian
    (layer_corrTerm_hermitian hA hB hV)

/-- Identify the summed family with the correction to the conjugated
Hamiltonian whenever the generator cancels `V₀` against `H`. -/
theorem layer_corr_identity (H : Vec d L →L[ℂ] Vec d L)
    (h : AdSeries.ad (clTotal A) H = -clTotal V₀) :
    NormedSpace.exp (clTotal A) * (H + clTotal B) *
        NormedSpace.exp (-clTotal A) =
      H + clTotal (familySum (corrTerm A B V₀)) := by
  have he := (corrected_series ha hb hv H h).unique
    (layer_corr_sums ha hb hv hκ' hκ hr).total
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

/-- Removing the first `j` coefficients leaves exactly the shifted series. -/
theorem layer_corr_remainder_sums (j : ℕ) :
    SumsTo (fun i => corrTerm A B V₀ (i+j))
      (familySum (corrTerm A B V₀) - ∑ i ∈ Finset.range j, corrTerm A B V₀ i) :=
  (layer_corr_sums ha hb hv hκ' hκ hr).drop j

lemma layer_corr_remainder_supported (j : ℕ) :
    SupportedFamily
      (familySum (corrTerm A B V₀) - ∑ i ∈ Finset.range j, corrTerm A B V₀ i) :=
  SupportedFamily.hasSum (f := fun i => corrTerm A B V₀ (i+j))
    (fun i => layer_corrTerm_supported ha hb hv (i+j))
    (layer_corr_remainder_sums ha hb hv hκ' hκ hr j)

lemma layer_corr_remainder_hermitian
    (hA : ∀ S, LinearMap.adjoint (A S) = -(A S))
    (hB : Hermitian B) (hV : Hermitian V₀) (j : ℕ) :
    Hermitian
      (familySum (corrTerm A B V₀) - ∑ i ∈ Finset.range j, corrTerm A B V₀ i) :=
  (layer_corr_remainder_sums ha hb hv hκ' hκ hr j).hermitian
    (fun i => layer_corrTerm_hermitian hA hB hV (i+j))

/-- Uniform weighted remainder estimate at every truncation order.
The factor two bounds the sum of the geometric series at ratio at most `1/2`. -/
theorem layer_corr_remainder (j : ℕ) :
    weight κ' (familySum (corrTerm A B V₀) -
        ∑ i ∈ Finset.range j, corrTerm A B V₀ i) ≤
      2 * (16 * weight κ A / (κ-κ'))^j * (weight κ B + weight κ V₀) := by
  let q := 16 * weight κ A / (κ-κ')
  have hq : 0 ≤ q := layer_corr_rate_nonneg A hκ
  have hq' : q < 1 := hr.trans_lt (by norm_num)
  have hs := (hasSum_geometric_of_lt_one hq hq').mul_right
    (q^j * (weight κ B + weight κ V₀))
  have hlim := layer_corr_remainder_sums ha hb hv hκ' hκ hr j
  refine (hlim.bound (κ := κ') hs (fun i =>
    (layer_corrTerm_weight A B V₀ hκ' hκ (i+j)).trans_eq
      (by rw [pow_add,mul_assoc]))).trans ?_
  have h2 : (1-q)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hq')).mpr (by
    change q ≤ 1/2 at hr
    linarith only [hr])
  have hw := add_nonneg (weight_nn κ B) (weight_nn κ V₀)
  exact (mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg hq j) hw)).trans_eq
    (mul_assoc (2:ℝ) (q^j) (weight κ B + weight κ V₀)).symm

/-- The full corrected family has a uniform weighted bound. -/
theorem layer_corr_weight :
    weight κ' (familySum (corrTerm A B V₀)) ≤
      2 * (weight κ B + weight κ V₀) := by
  simpa only [Finset.sum_range_zero,sub_zero,pow_zero,mul_one] using
    layer_corr_remainder ha hb hv hκ' hκ hr 0

/-- The change from the constant coefficient is first order in the generator. -/
theorem layer_corr_change :
    weight κ' (familySum (corrTerm A B V₀) - (B-V₀)) ≤
      2 * (16 * weight κ A / (κ-κ')) * (weight κ B + weight κ V₀) := by
  simpa only [Finset.sum_range_one,corr_zero,pow_one] using
    layer_corr_remainder ha hb hv hκ' hκ hr 1

/-- Retaining the constant and linear commutator terms leaves a quadratic
error in the weighted size of the generator. -/
theorem layer_corr_quadratic_remainder :
    weight κ' (familySum (corrTerm A B V₀) -
        (B - V₀ + (bracket A B - (2:ℂ)⁻¹ • bracket A V₀))) ≤
      2 * (16 * weight κ A / (κ-κ'))^2 * (weight κ B + weight κ V₀) := by
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,corr_zero,corr_one] using
    layer_corr_remainder ha hb hv hκ' hκ hr 2

end Circuit

end FromZero
