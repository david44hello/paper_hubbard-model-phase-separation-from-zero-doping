-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Spatial
public import FixedU.HPad
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

/-- The mass of any cube event is bounded by the squared norm of the vector. -/
lemma test_pureOp_range (ψ : Vec d L) (P : ℝ → Prop) (q : ℕ) (z : V d L) :
    test (d := d) (pureOp ψ) P q z ∈ Set.Icc (0:ℝ) (‖ψ‖ ^ 2) := by
  unfold test
  simp_rw [pure_prob]
  refine ⟨Finset.sum_nonneg fun X _ => ?_,?_⟩
  · split <;> [exact sq_nonneg _; exact le_rfl]
  · rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun X _ => ?_
    split <;> [exact le_rfl; exact sq_nonneg _]

/-- Restricting the origins costs at most the number of discarded origins
times the squared norm. No ground state assumption is needed. -/
lemma totalTest_restrict_bounds (ψ : Vec d L) (P : ℝ → Prop) (q : ℕ)
    (S : SetOfSites d L) :
    (∑ z ∈ S, test (d := d) (pureOp ψ) P q z) ≤
      totalTest (d := d) (pureOp ψ) P q ∧
    totalTest (d := d) (pureOp ψ) P q ≤
      (∑ z ∈ S, test (d := d) (pureOp ψ) P q z) +
        (Sᶜ.card : ℝ) * ‖ψ‖ ^ 2 := by
  unfold totalTest
  rw [← Finset.sum_add_sum_compl S]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun z _ =>
    (test_pureOp_range (d := d) ψ P q z).1),add_le_add le_rfl ?_⟩
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Sᶜ)
      (fun z _ => (test_pureOp_range (d := d) ψ P q z).2)

variable {M q : ℕ} [NeZero M]

/-- Every event on the signed missing charge is preserved at an interior
origin. The fermionic gauge disappears upon taking squared norms. -/
lemma test_padVec_place (hLM : L < M) (hqL : q ≤ L) {z : V d L}
    (hz : z ∈ Pad.core d L q) (ψ : Vec d L) (P : ℝ → Prop) :
    test (d := d) (pureOp (HPad.padVec (Pad.place d hLM) ψ)) P q
        (Pad.place d hLM z) =
      test (d := d) (pureOp ψ) P q z := by
  unfold test
  simp_rw [pure_prob]
  symm
  refine Fintype.sum_of_injective (HPad.padConf (Pad.place d hLM))
    (HPad.padConf_inj (Pad.place d hLM)) _ _ (fun T hT => ?_) (fun S => ?_)
  · simp [HPad.padVec_out (Pad.place d hLM) ψ hT]
  · rw [HPad.missing_padConf_place hLM hqL hz S,HPad.padVec_norm_sq_apply]

/-- The sums on the original core and its image agree exactly. -/
lemma sum_test_padVec_core (hLM : L < M) (hqL : q ≤ L)
    (ψ : Vec d L) (P : ℝ → Prop) :
    (∑ w ∈ (Pad.core d L q).map (Pad.place d hLM),
      test (d := d) (pureOp (HPad.padVec (Pad.place d hLM) ψ)) P q w) =
    ∑ z ∈ Pad.core d L q, test (d := d) (pureOp ψ) P q z := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun z hz =>
    test_padVec_place (d := d) hLM hqL hz ψ P

/-- The complement of the embedded core includes the new sites as well
as the discarded origins of the original torus. -/
lemma card_compl_map_pad_core (d : Dim) (hLM : L < M) (q : ℕ) :
    (((Pad.core d L q).map (Pad.place d hLM))ᶜ.card : ℝ) =
      Pad.loss d M (M - L + q) := by
  rw [← Pad.core_loss d M (M - L + q),Finset.card_compl,Finset.card_compl,
    Finset.card_map,Pad.core_card,Pad.core_card,
    show M - (M - L + q + 2) = L - (q + 2) by omega]

/-- The larger torus has at least as many origins outside the common core. -/
lemma pad_loss_le_enlarged (d : Dim) (hLM : L < M) (q : ℕ) :
    Pad.loss d L q ≤ Pad.loss d M (M - L + q) := by
  rw [← Pad.core_loss d L q,← card_compl_map_pad_core d hLM q,
    Finset.card_compl,Finset.card_compl,Finset.card_map]
  exact Nat.cast_le.mpr (Nat.sub_le_sub_right
    (Fintype.card_le_of_injective (Pad.place d hLM) (Pad.place d hLM).injective) _)

/-- Two-sided padding comparison for an arbitrary event. Each direction
uses the exact number of discarded origins on its own torus. In particular
the first inequality retains the loss of `HPad.sum_middle_padVec_le`. -/
theorem totalTest_padVec_bounds (hLM : L < M) (hqL : q ≤ L)
    (ψ : Vec d L) (P : ℝ → Prop) :
    totalTest (d := d) (pureOp ψ) P q ≤
      totalTest (d := d) (pureOp (HPad.padVec (Pad.place d hLM) ψ)) P q +
        Pad.loss d L q * ‖ψ‖ ^ 2 ∧
    totalTest (d := d) (pureOp (HPad.padVec (Pad.place d hLM) ψ)) P q ≤
      totalTest (d := d) (pureOp ψ) P q +
        Pad.loss d M (M - L + q) * ‖ψ‖ ^ 2 := by
  have hl := totalTest_restrict_bounds (d := d) ψ P q (Pad.core d L q)
  have hm := totalTest_restrict_bounds (d := d)
    (HPad.padVec (Pad.place d hLM) ψ) P q
    ((Pad.core d L q).map (Pad.place d hLM))
  rw [Pad.core_loss d L q] at hl
  rw [sum_test_padVec_core (d := d) hLM hqL ψ P,
    card_compl_map_pad_core d hLM q,HPad.padVec_norm] at hm
  exact ⟨hl.2.trans (add_le_add hm.1 le_rfl),
    hm.2.trans (add_le_add hl.1 le_rfl)⟩

/-- A common additive error for the two directions. -/
theorem abs_totalTest_sub_padVec_le_loss (hLM : L < M) (hqL : q ≤ L)
    (ψ : Vec d L) (P : ℝ → Prop) :
    |totalTest (d := d) (pureOp ψ) P q -
      totalTest (d := d) (pureOp (HPad.padVec (Pad.place d hLM) ψ)) P q| ≤
        Pad.loss d M (M - L + q) * ‖ψ‖ ^ 2 := by
  obtain ⟨hl,hm⟩ := totalTest_padVec_bounds (d := d) hLM hqL ψ P
  have he := mul_le_mul_of_nonneg_right (pad_loss_le_enlarged d hLM q)
    (sq_nonneg ‖ψ‖)
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_iff_le_add'.mpr hl).trans he,sub_le_iff_le_add'.mpr hm⟩

/-- Surface estimate for the difference of the origin sums. Strict
enlargement makes the effective boundary width positive even for `q = 0`. -/
theorem abs_totalTest_sub_padVec_le (hLM : L < M) (hqL : q ≤ L)
    (ψ : Vec d L) (P : ℝ → Prop) :
    |totalTest (d := d) (pureOp ψ) P q -
      totalTest (d := d) (pureOp (HPad.padVec (Pad.place d hLM) ψ)) P q| ≤
        3 * (d.toNat : ℝ) * ((M - L + q : ℕ) : ℝ) *
          (M : ℝ) ^ (d.toNat - 1) * ‖ψ‖ ^ 2 := by
  have hw : 0 < M - L + q := by omega
  exact (abs_totalTest_sub_padVec_le_loss (d := d) hLM hqL ψ P).trans
    (mul_le_mul_of_nonneg_right (HPad.loss_pos_le d M hw) (sq_nonneg _))

/-- Unit-vector form for Theorem 1.3. Both upper bounds on bad events
and lower bounds on rich events transfer with leading coefficient one. -/
theorem abs_totalTest_sub_padVec_le_unit (hLM : L < M) (hqL : q ≤ L)
    {ψ : Vec d L} (hψ : ‖ψ‖ = 1) (P : ℝ → Prop) :
    |totalTest (d := d) (pureOp ψ) P q -
      totalTest (d := d) (pureOp (HPad.padVec (Pad.place d hLM) ψ)) P q| ≤
        3 * (d.toNat : ℝ) * ((M : ℝ) - (L : ℝ) + (q : ℝ)) *
          (M : ℝ) ^ (d.toNat - 1) := by
  simpa only [hψ,one_pow,mul_one,Nat.cast_add,Nat.cast_sub hLM.le] using
    abs_totalTest_sub_padVec_le (d := d) hLM hqL ψ P

end FromZero
