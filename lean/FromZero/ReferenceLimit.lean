-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ZeroReference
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


def HasReference (D₀ : Setup) (Z : Potential d L) (U η : ℝ) :=
  ∃ f : Ensemble d L, energy Z U (mZero d U) f Finset.univ ≤ η * volume d U L ∧
    defectFee U f Finset.univ ≤ referenceRate d D₀ * volume d U L

lemma reference_pos (d : Dim) (D₀ : Setup) : 0 < referenceRate d D₀ := by
  have h := Circuit.defectNormCap_pos d D₀.hc
  have hn : 0 < d.toNat := by cases d <;> decide
  unfold referenceRate
  positivity

theorem reference_limit (d : Dim) (D₀ : Setup) (hu : 0 < U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D₀ U Z →
      HasReference D₀ Z U η := by
  have hr := HubbardSurface.polaronR_pos d hu
  let δ := η / polaronR d U ^ d.toNat / polaronR d U ^ 2
  filter_upwards [bulk_zero_limit d hu (show 0 < δ by unfold δ; positivity)] with L hL
  intro inst Z hz
  have h4 := hz.2.1
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos L) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  obtain ⟨ψ,hψ,hn,he⟩ := transformed_trial hz (Nat.zero_le _)
  refine ⟨pureState (d := d) ψ hn,?_,reference_fee hz hψ hn he⟩
  rw [pure_grand hz.2.2.1 hu (Nat.zero_le _) hψ hn,grandCost,he,zero_identity,hn]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_le.mp (hL hev)).2
    (Nat.cast_nonneg (α := ℝ) (torusSites d L))) (sq_nonneg (polaronR d U))
  have h₂ : polaronR d U ^ 2 * (δ * torusSites d L) = η * volume d U L := by
    unfold δ volume
    field_simp
  push_cast
  linarith only [h₁,h₂]

lemma small_sample {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) {z : ℝ}
    (h : ∑ x, f x ≤ (Fintype.card α:ℝ) * z) : ∃ x, f x ≤ z := by
  by_contra! hn
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hn x)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hh
  exact (not_lt_of_ge h) hh

end FromZero.Patch
