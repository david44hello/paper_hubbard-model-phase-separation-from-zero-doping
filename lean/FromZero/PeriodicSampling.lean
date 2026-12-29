-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ResidualSum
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

open Spin Coherent
variable {D₀ : Setup} {m p b η : ℝ} {s : V d L}

def multipleFour (d : Dim) {L : ℕ} [NeZero L] (s : V d L) := s - offset d s

def samples (d : Dim) := (Fintype.card (Draw d 4):ℝ)

lemma sample_sum {w : V d L → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ s, w (multipleFour d s) ≤ samples d * ∑ s, w s := by
  let F (s : V d L) (u : Draw d 4) := w (s - CellSurface.shiftSite u)
  have h (s : V d L) : w (multipleFour d s) ≤ ∑ u, F s u := by
    obtain ⟨u,hu⟩ := offset_fits le_rfl s
    have he : w (multipleFour d s) = F s u := by rw [multipleFour,← hu]
    rw [he]
    exact Finset.single_le_sum (f := F s) (fun _ _ => hw _) (Finset.mem_univ _)
  have ha (u : Draw d 4) : ∑ s, F s u = ∑ s, w s :=
    Equiv.sum_comp (Equiv.subRight (CellSurface.shiftSite u)) w
  refine (Finset.sum_le_sum (fun s _ => h s)).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [ha,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,samples]

lemma site_mean (w : V d L → ℝ) :
    (Outside.unifSiteLaw d L).mean w = (∑ s, w s) / torusSites d L := by
  rw [Law.mean]
  simp only [Outside.unifSiteLaw,← Finset.mul_sum,div_eq_inv_mul,mul_one]

lemma sample_mean {w : V d L → ℝ} (hw : ∀ x, 0 ≤ w x) :
    (Outside.unifSiteLaw d L).mean (fun s => w (multipleFour d s)) ≤
      samples d * (Outside.unifSiteLaw d L).mean w := by
  rw [site_mean,site_mean,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sample_sum hw) (Nat.cast_nonneg _)

lemma sample_region (hu : 0 < U) (A : SetOfSites d L) {w : V d L → ℝ}
    (hw : ∀ x, 0 ≤ w x) {D : ℝ} (h : ∑ x, w x ≤ D * volume d U L) :
    (Outside.unifSiteLaw d L).mean (fun s => ∑ x ∈ A, w (multipleFour d s + x)) ≤
      samples d * D * regionVol (d := d) U A := by
  have hs : 0 ≤ samples d := Nat.cast_nonneg _
  have hp := HubbardSurface.polaronR_pos d hu
  have hn := torusSites_pos_real d (L := L)
  refine (sample_mean (w := fun s => ∑ x ∈ A, w (s+x))
    (fun _ => Finset.sum_nonneg fun _ _ => hw _)).trans ?_
  rw [site_mean,all_shifts]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) hn.le) hs).trans_eq ?_
  unfold regionVol volume
  field_simp

end FromZero.Patch
