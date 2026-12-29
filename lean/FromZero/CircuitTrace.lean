-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Gates
public import FromZero.LayerRemainder
public import FromZero.PeriodicSeries
public import FromZero.SupportClosure
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Circuit
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys NormedSpace

variable {d : Dim} {L : ℕ} [NeZero L] {n j : ℕ}
  {U : ℝ} {A B W : ℕ → Family d L}

def boundedSize (r : ℕ) (F : Family d L) :=
  ∀ S : SetOfSites d L, r < S.card → F S = 0

structure Trace (U : ℝ) (n : ℕ) (A B W : ℕ → Family d L) : Prop where
  start : B 0 = hops
  layer : ∀ j ≤ n, Layer (A j)
  supp : ∀ j ≤ n, SupportedFamily (A j)
  sym : ∀ j ≤ n, periodic (A j)
  removed : ∀ j ≤ n, SupportedFamily (W j) ∧ Hermitian (W j) ∧ periodic (W j) ∧ boundedSize 3 (W j)
  cancel : ∀ j ≤ n, AdSeries.ad (clTotal (A j)) (BeforeCut.penalty d L U) = -clTotal (W j)
  sums : ∀ j ≤ n, SumsTo (corrTerm (A j) (B j) (W j)) (B (j+1))

lemma corr_size {a b v f : Family d L} {r : ℕ} (ha : Layer a)
    (hb : boundedSize r b) (hv : boundedSize r v)
    (hs : SumsTo (corrTerm a b v) f) : boundedSize (3*r) f := by
  intro S hS
  refine sumsTo_zero_at hs fun k => ?_
  rw [corrTerm,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,adPower_layer_zero ha hb k S hS,
    adPower_layer_zero ha hv k S hS,smul_zero,smul_zero,sub_zero]

namespace Trace
variable (tr : Trace U n A B W)
include tr

theorem state (hj : j ≤ n+1) :
    SupportedFamily (B j) ∧ Hermitian (B j) ∧ boundedSize (3^(j+1)) (B j) := by
  induction j with
  | zero =>
    rw [tr.start]
    exact ⟨hop_family _ _,hops_isSymmetric,fun S hS => (zero_large (by omega : 2 < S.card)).2⟩
  | succ j ih =>
    have hj' : j ≤ n := Nat.le_of_succ_le_succ hj
    obtain ⟨hB,hs,hsize⟩ := ih (by omega)
    obtain ⟨hW,hw,_,hv⟩ := tr.removed j hj'
    have ha := tr.layer j hj'
    have hV : boundedSize (3^(j+1)) (W j) := by
      have hh : 3 ≤ 3^(j+1) := le_self_pow₀ (by decide) (by omega)
      exact fun S hS => hv S (hh.trans_lt hS)
    rw [pow_succ' 3 (j+1)]
    exact ⟨SupportedFamily.hasSum (layer_corrTerm_supported (tr.supp j hj') hB hW)
      (tr.sums j hj'),(tr.sums j hj').hermitian
        (layer_corrTerm_hermitian (fun S => (ha.2.1 S).1) hs hw),
      corr_size ha hsize hV (tr.sums j hj')⟩

lemma intertwine (hj : j ≤ n) :
    exp (clTotal (A j)) * (BeforeCut.penalty d L U + clTotal (B j)) =
      (BeforeCut.penalty d L U + clTotal (B (j+1))) * exp (clTotal (A j)) := by
  have ht := (corrected_series (tr.supp j hj) (tr.state (by omega : j ≤ n+1)).1
    (tr.removed j hj).1 _ (tr.cancel j hj)).unique (tr.sums j hj).total
  have he := (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
  let T := clTotal (A j)
  have hi : exp (-T) * exp T = 1 := by
    let +nondep : NormedAlgebra ℚ (Vec d L →L[ℂ] Vec d L) := .restrictScalars ℚ ℂ _
    let : CompleteSpace (Vec d L →L[ℂ] Vec d L) := clm_complete (Vec d L)
    rw [← exp_add_of_commute (Commute.refl T).neg_left,neg_add_cancel,exp_zero]
  rw [← he, mul_assoc (_ * _),hi,mul_one]

theorem action (hj : j ≤ n) :
    unitaryProduct A j * starting d L U =
      (BeforeCut.penalty d L U + clTotal (B (j+1))) * unitaryProduct A j := by
  induction j with
  | zero =>
    have h := tr.intertwine hj
    rw [tr.start] at h
    rw [start_eq]
    exact h
  | succ j ih =>
    change exp (clTotal (A (j+1))) * unitaryProduct A j * _ =
      _ * (exp (clTotal (A (j+1))) * unitaryProduct A j)
    rw [mul_assoc,ih (by omega),← mul_assoc,tr.intertwine hj,mul_assoc]

theorem exact_rotation :
    conjugate (gates tr.layer) (hubbardModelOp (torusGraph d.toNat L) U) =
      (U:ℂ) • D d L + total (second d L U) + total (B (n+1) - second d L U) := by
  rw [Assemble.sub_total,add_assoc,add_sub_cancel]
  apply LinearMap.ext
  intro ψ
  have hx := DFunLike.congr_fun (tr.action le_rfl) ((gates tr.layer).symm ψ)
  have hy (x : Vec d L) : unitaryProduct A n x = gates tr.layer x := rfl
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hy ((gates tr.layer).symm ψ),
    (gates tr.layer).apply_symm_apply] at hx
  exact hx

theorem remainder :
    let T := B (n+1) - second d L U
    Local T ∧ Hermitian T ∧ periodic T ∧ boundedSize (3^(n+2)) T := by
  obtain ⟨hs,hh,hc⟩ := tr.state le_rfl
  refine ⟨hs.locality.diff (exchange_regular U).1,hh.diff (second_symm d L U),
    periodic_expansion_remainder U tr.start tr.sym (fun j hj => (tr.removed j hj).2.2.1)
      tr.sums,?_⟩
  intro S hS
  have h3 : 3 ≤ 3^(n+2) := le_self_pow₀ (by decide) (by omega)
  rw [Pi.sub_apply,hc S hS,second_large U (h3.trans_lt hS),sub_zero]

end Trace

end FromZero.Circuit
