-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DebitBudget
public import FromZero.SpatialScale
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}
variable {t : G.Record} {i : ℕ} {δ a : ℝ}

def cheap (d : Dim) (B F C U s δ : ℝ) :=
  F * (2+80*3^d.toNat) ≤ δ*s ∧
  F * 80 * s^d.toNat ≤ δ * (polaronR d U ^ 2 * U) ∧
  (B+F) * Real.sqrt U ≤ δ * U ∧
  (B+F) * polaronR d U ^ 2 * Real.sqrt U * (C/U * exchangeJ U) ≤ δ * (s^2)⁻¹

lemma eventual_sqrt {α β : ℝ} (hβ : 0 < β) :
    ∀ᶠ U : ℝ in atTop, α * Real.sqrt U ≤ β * U := by
  filter_upwards [eventually_ge_atTop ((α / β)^2),eventually_ge_atTop (0:ℝ)] with U h hu
  have h' := (div_le_iff₀' hβ).mp (Real.le_sqrt_of_sq_le h)
  simpa only [mul_assoc,Real.mul_self_sqrt hu] using
    mul_le_mul_of_nonneg_right h' (Real.sqrt_nonneg U)

theorem cheap_eventually (d : Dim) (hδ : 0 < δ) (hF : 0 ≤ F) (hc : 0 < C₀)
    (B : ℝ → ℝ) (hB : ∀ S, 0 ≤ B S) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ s ∈ Set.Icc S (S+1),
      cheap d (B S) F C₀ U s δ := by
  have hR : Tendsto (polaronR d) atTop atTop := by
    have ht := (FixedU.size_large d).comp FixedU.small_exchange
    exact ht.congr (fun U => by
      simp [Function.comp_apply,show 4 / exchangeJ U = U from exchange_of_inverse U])
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (F * (2+80*3^d.toNat) / δ)] with S hS hS'
  have ht : 0 < δ * ((S+1)^2)⁻¹ := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),hR.eventually_ge_atTop 1,
    eventually_ge_atTop (F*80*(S+1)^d.toNat/δ),
    eventual_sqrt (α := B S + F) hδ,
    eventual_sqrt (α := (B S + F) * (C₀ * 4)) ht] with U hu hr hu₁ hu₂ hu₃
  intro s hs
  have hs₀ := zero_lt_one.trans_le (hS.trans hs.1)
  refine ⟨(div_le_iff₀' hδ).mp (hS'.trans hs.1),?_,hu₂,?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le hs.2 d.toNat)
      (by positivity : 0 ≤ F*80)).trans (((div_le_iff₀' hδ).mp hu₁).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le
          (one_le_pow₀ hr)) hδ.le))
  have hsq : polaronR d U ^ 2 ≤ U :=
    (pow_le_pow_right₀ hr (WeakExchange.dim_two_le d)).trans (scale_le_U hu hr)
  have hn := add_nonneg (hB S) hF
  have hJ : 0 ≤ exchangeJ U := div_nonneg (by norm_num) hu.le
  calc
    _ ≤ (B S + F) * U * Real.sqrt U * (C₀/U * exchangeJ U) := by gcongr
    _ = ((B S + F) * (C₀*4) * Real.sqrt U) / U := by
      unfold exchangeJ
      field_simp
    _ ≤ δ * ((S+1)^2)⁻¹ := (div_le_iff₀ hu).mpr hu₃
    _ ≤ δ * (s^2)⁻¹ := mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hs₀ 2) (pow_le_pow_left₀ hs₀.le hs.2 2)) hδ.le

end FromZero.Record
