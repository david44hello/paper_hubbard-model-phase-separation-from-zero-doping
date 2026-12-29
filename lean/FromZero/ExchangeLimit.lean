-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ZeroTrial
public import HubbardSurface.CellMeas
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


def residual (d : Dim) (U : ℝ) (n : ℕ) :=
  let L := 2*(2*n)+4
  undopedMax (torusGraph d.toNat L) / (L:ℝ)^d.toNat - (-rawHub d U L 0 / exchangeJ U)

lemma residual_limit (d : Dim) (hu : 0 < U) :
    Tendsto (residual d U) atTop (𝓝 (exchangeDensity d.toNat - background d U)) := by
  let L (n : ℕ) := 2*(2*n)+4
  have he (n) : IsEvenTorusSize (L n) := ⟨by unfold L; omega,⟨2*n+2,by unfold L; omega⟩⟩
  have ht : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ L n by unfold L; omega) tendsto_id
  have hz := hasLimit_rawHub d hu.le 0 ⟨le_rfl,zero_le_one⟩ L (fun _ => 0)
    (fun n => ⟨he n,Nat.zero_le _⟩) ht (by simp [holeDensity])
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hb := (exchange_density_tendsto d.toNat (by cases d <;> decide)).1.comp hd
  exact hb.sub (hz.neg.div_const _)

lemma residual_eq (d : Dim) (hu : 0 < U) (n : ℕ) :
    let L := 2*(2*n)+4
    residual d U n = (rawH d L U 0 - torusF d L U 0) /
      (exchangeJ U * torusSites d L) := by
  intro L
  rw [zero_identity,CellMeas.torusF_zero_eq_neg_mul_undopedMax d L U hu]
  have hN : 0 < (torusSites d L:ℝ) := torusSites_pos_real d
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  change undopedMax (torusGraph d.toNat L) / (L:ℝ)^d.toNat - _ = _
  rw [← Nat.cast_pow]
  change undopedMax (torusGraph d.toNat L) / (torusSites d L:ℝ) -
    (-rawHub d U L 0 / exchangeJ U) = _
  field_simp
  ring

theorem exchange_limit (d : Dim) (hu : 0 < U) (ε : ℝ)
    (hf : ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L →
      rawH d L U 0 ≤ torusF d L U 0 + ε * exchangeJ U * torusSites d L) :
    exchangeDensity d.toNat - (-rawE d U 0 / exchangeJ U) ≤ ε := by
  apply le_of_tendsto (residual_limit d hu)
  refine Eventually.of_forall fun n => ?_
  rw [residual_eq d hu]
  let L := 2*(2*n)+4
  have h4 : 4 ∣ L := ⟨n+1,by unfold L; omega⟩
  have hp : 0 < exchangeJ U * (torusSites d L:ℝ) :=
    mul_pos (div_pos (by norm_num) hu) (torusSites_pos_real d)
  exact (div_le_iff₀ hp).mpr (by linarith only [hf L h4])

lemma reference_lower {D₀ : Setup} (hu : 0 < U) (hav : available d D₀ U) :
    exchangeDensity d.toNat - background d U ≤ D₀.C/U := by
  refine exchange_limit d hu _ ?_
  intro L inst h4
  obtain ⟨Z,hZ⟩ := hav L h4
  exact zero_trial hZ

end FromZero.Patch
