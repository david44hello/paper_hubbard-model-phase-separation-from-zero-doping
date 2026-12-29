-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Circuit
public import ExactHubbard.Assembly
public import FromZero.SupportClosure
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

/-- The constant and linear commutator coefficients of the first
corrected rotation, before taking the diagonal part. -/
def firstCorrected (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Family d L :=
  stepTerm U (hops : Family d L) 0 + stepTerm U (hops : Family d L) 1

/-- A volume-independent constant for the high part of the first
corrected interaction. -/
def shortLayerCap (d : Dim) : ℝ := 384 * (hopCap d)^2

lemma shortLayerCap_pos (d : Dim) : 0 < shortLayerCap d := by
  have hd := HubbardSurface.Sec1.dim_toReal_pos d
  unfold shortLayerCap hopCap
  positivity

/-- Both retained coefficients preserve polynomial locality,
Hermiticity and translation covariance. -/
lemma firstCorrected_regular (U : ℝ) :
    BeforeCut.Regular (firstCorrected d L U) := by
  have hr := regular_hops d L
  have hs := (hr.support.term U 0).difference ((hr.support.term U 1).scale (-1))
  have ht := (hr.trans.term U 0).diff ((hr.trans.term U 1).scale (-1))
  rw [neg_one_smul,sub_neg_eq_add] at hs ht
  exact ⟨hs,Assemble.add_herm (hr.symm.term U 0) (hr.symm.term U 1),ht⟩

lemma firstCorrected_diag (U : ℝ) :
    diag (firstCorrected d L U) = second d L U :=
  first_two d L U

/-- The constant coefficient is already diagonal. All the remaining
high part comes from the linear commutator coefficient. -/
lemma firstCorrected_high (U : ℝ) :
    high (firstCorrected d L U) =
      high (stepTerm U (hops : Family d L) 1) := by
  rw [firstCorrected,step_constant,high,high,map_add,diag_diag]
  abel

lemma firstCorrected_high_regular (U : ℝ) :
    BeforeCut.Regular (high (firstCorrected d L U)) := by
  have hr := firstCorrected_regular (d := d) (L := L) U
  refine ⟨hr.support.off,?_,hr.trans.diff hr.trans.diag⟩
  rw [high,firstCorrected_diag]
  exact hr.symm.diff (second_symm d L U)

/-- A nonzero linear coefficient requires two intersecting nonzero
supports of the original family. The generator and the high projection
both preserve pointwise vanishing. -/
lemma step_one_support {A : Family d L} {U : ℝ} {S : SetOfSites d L}
    (hn : stepTerm U A 1 S ≠ 0) :
    ∃ T F : SetOfSites d L, A T ≠ 0 ∧ A F ≠ 0 ∧
      T ∪ F = S ∧ (T ∩ F).Nonempty := by
  by_contra h
  have hz (B : Family d L) (hb : ∀ F, A F = 0 → B F = 0) :
      bracket (generator U A) B S = 0 := by
    by_contra hne
    obtain ⟨T,F,ht,hf,he,hi⟩ := bracket_support hne
    refine h ⟨T,F,?_,fun hF => hf (hb F hF),he,hi⟩
    intro hT
    exact ht (by simp [generator,hT,inverseD_zero])
  have hv (F : SetOfSites d L) (hF : A F = 0) : high A F = 0 := by
    simp [high,BeforeCut.diag_apply,hF,pinchDoublons]
  apply hn
  rw [stepTerm,corr_one,Pi.sub_apply,Pi.smul_apply,
    hz A (fun _ hF => hF),hz (high A) hv,smul_zero,sub_zero]

/-- Every nonzero term of the first corrected interaction is supported
on the union of two intersecting torus bonds. The two bonds may coincide. -/
theorem firstCorrected_bonds {U : ℝ} {S : SetOfSites d L}
    (hn : firstCorrected d L U S ≠ 0) :
    ∃ (i j : Fin d.toNat) (x y : V d L),
      torusBond (d := d) i x ∪ torusBond (d := d) j y = S ∧
      (torusBond (d := d) i x ∩ torusBond (d := d) j y).Nonempty := by
  have bond (T : SetOfSites d L) (ht : hops T ≠ 0) :
      ∃ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x = T := by
    obtain ⟨a,b,ha,he⟩ := hop_pair_support T ht
    exact exists_torusBond_of_adj ha he
  by_cases hs : hops S = 0
  · have h1 : stepTerm U (hops : Family d L) 1 S ≠ 0 := by
      intro hz
      apply hn
      rw [firstCorrected,step_constant,Pi.add_apply,hz,add_zero,
        BeforeCut.diag_apply,hs]
      simp [pinchDoublons]
    obtain ⟨T,F,ht,hf,he,hi⟩ := step_one_support h1
    obtain ⟨i,x,hx⟩ := bond T ht
    obtain ⟨j,y,hy⟩ := bond F hf
    refine ⟨i,j,x,y,?_⟩
    rw [hx,hy]
    exact ⟨he,hi⟩
  · obtain ⟨i,x,hx⟩ := bond S hs
    exact ⟨i,i,x,x,by simp [hx],⟨x,by simp [torusBond]⟩⟩

/-- Two bonds with a common site occupy at most three sites.
This bound also holds on the smallest tori. -/
lemma firstCorrected_card {U : ℝ} {S : SetOfSites d L}
    (hn : firstCorrected d L U S ≠ 0) : S.card ≤ 3 := by
  obtain ⟨i,j,x,y,he,hi⟩ := firstCorrected_bonds hn
  have ht : (torusBond (d := d) i x).card ≤ 2 := bond_card rfl
  have hf : (torusBond (d := d) j y).card ≤ 2 := bond_card rfl
  have hp := Finset.card_pos.mpr hi
  have hu := Finset.card_union_add_card_inter
    (torusBond (d := d) i x) (torusBond (d := d) j y)
  rw [he] at hu
  omega

lemma firstCorrected_zero (U : ℝ) {S : SetOfSites d L} (hs : 3 < S.card) :
    firstCorrected d L U S = 0 := by
  by_contra hn
  exact hs.not_ge (firstCorrected_card hn)

lemma firstCorrected_high_zero (U : ℝ) {S : SetOfSites d L} (hs : 3 < S.card) :
    high (firstCorrected d L U) S = 0 := by
  rw [high,Pi.sub_apply,firstCorrected_diag,firstCorrected_zero U hs,
    second_large U hs,sub_zero]

/-- The linear coefficient has a quadratic bound in the input weight
and gains one inverse power of the repulsion. No convergence assumption
on the full rotation series is needed. -/
lemma step_one_weight {A : Family d L} {U C : ℝ} (hu : 0 < U)
    (ha : weight 2 A ≤ C) :
    weight 1 (stepTerm U A 1) ≤ 192 * C^2 / U := by
  have hc := (weight_nn 2 A).trans ha
  have hoff := (high_bound 2 A).trans
    (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hr : stepRate 2 1 U A ≤ 64 * C / U := by
    refine (step_ratio hu (by norm_num : (1:ℝ) < 2) A).trans ?_
    rw [show (2:ℝ)-1 = 1 by norm_num,mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [hoff]) hu.le
  refine (step_coefficient zero_le_one (by norm_num : (1:ℝ) < 2) U A 1).trans ?_
  rw [pow_one]
  refine (mul_le_mul hr
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 3))
    (mul_nonneg (by norm_num) (weight_nn _ _)) (by positivity)).trans_eq ?_
  ring

lemma firstCorrected_weight {U : ℝ} (hu : 0 < U) :
    weight 1 (firstCorrected d L U) ≤
      hopCap d + 192 * (hopCap d)^2 / U := by
  rw [firstCorrected,step_constant]
  have hd := (diag_bound 1 (hops : Family d L)).trans
    ((weight_mono (by norm_num : (1:ℝ) ≤ 2) _).trans (hops_weight d L))
  exact (weight_add _ _ _).trans
    (add_le_add hd (step_one_weight hu (hops_weight d L)))

/-- Uniform inverse-repulsion estimate for the high part of the
actual two-coefficient interaction. -/
theorem firstCorrected_high_weight {U : ℝ} (hu : 0 < U) :
    weight 1 (high (firstCorrected d L U)) ≤ shortLayerCap d / U := by
  rw [firstCorrected_high]
  refine (high_bound 1 _).trans ?_
  refine (mul_le_mul_of_nonneg_left (step_one_weight hu (hops_weight d L))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold shortLayerCap
  ring

/-- The first corrected interaction is a supported Hermitian covariant
family of range at most three. Its diagonal is exactly the second-order
interaction, and its high part is uniformly small in the torus volume. -/
theorem shortLayer (d : Dim) (L : ℕ) [NeZero L] {U : ℝ} (hu : 0 < U) :
    let R := stepTerm U (hops : Family d L) 0 +
      stepTerm U (hops : Family d L) 1
    SupportedFamily R ∧ Hermitian R ∧ Covariant R ∧
      (∀ S : SetOfSites d L, 3 < S.card → R S = 0) ∧
      weight 1 (high R) ≤ shortLayerCap d / U ∧
      diag R = second d L U := by
  intro R
  have hr := firstCorrected_regular (d := d) (L := L) U
  exact ⟨hr.support,hr.symm,hr.trans,
    fun _ hs => firstCorrected_zero U hs,
    firstCorrected_high_weight (d := d) (L := L) hu,
    firstCorrected_diag (d := d) (L := L) U⟩

end Circuit

end FromZero
