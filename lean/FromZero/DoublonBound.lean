-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DefectNorm
public import FromZero.SpatialScale
public import FromZero.BulkFloor
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {U K : ℝ} {h : ℕ}
    {Z : Potential d L} {ψ : Vec d L} {D₀ : Setup}

lemma raw_zero_nonpos (d : Dim) (hu : 0 < U) : rawE d U 0 ≤ 0 := by
  let L := fun n : ℕ => 2*(n+2)
  have he (n : ℕ) : IsEvenTorusSize (L n) := ⟨by unfold L; omega,even_two.mul_right _⟩
  have ht : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ L n by unfold L; omega) tendsto_id
  have hz := hasLimit_rawHub d hu.le 0 ⟨le_rfl,zero_le_one⟩ L (fun _ => 0)
    (fun n => ⟨he n,Nat.zero_le _⟩) ht (by simp [holeDensity])
  apply le_of_tendsto hz
  exact Eventually.of_forall fun n => by
    have : NeZero (L n) := ⟨even_size_ne_zero (he n)⟩
    simpa [holeDensity] using rawHub_le_endpoint d U (Nat.zero_le (torusSites d (L n)))

lemma doublon_upper {A : Op d L} (hn : ‖ψ‖ = 1)
    (ha : onorm (d := d) (A - (U:ℂ) • D d L) ≤ K * torusSites d L) :
    U * expect (D d L) ψ ≤ expect A ψ + K * torusSites d L := by
  have ht := (bilin_cost (A - (U:ℂ) • D d L) ψ ψ).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (norm_nonneg _))
  rw [hn,one_mul,mul_one,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,
    inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul] at ht
  unfold expect
  linarith only [(abs_le.mp ht).1]

lemma energy_upper (hu : 0 < U) (hr : 1 ≤ polaronR d U) (hm : mZero d U ≤ kappaConst d + 1)
    (hh : h ≤ torusSites d L) (hn : ‖ψ‖ = 1)
    (hc : |grandCost Z U h ψ| ≤ volume d U L) :
    expect (Z.ham U) ψ ≤ (kappaConst d+2) * torusSites d L := by
  have hk := Sec1.kappaConst_pos d
  have hN := torusSites_pos_real d (L := L)
  have h0 := mul_nonpos_of_nonpos_of_nonneg (raw_zero_nonpos d hu) hN.le
  have h₁ := mul_le_mul hm (Nat.cast_le (α := ℝ) |>.mpr hh)
    (Nat.cast_nonneg _) (by positivity)
  have h₂ := (abs_le.mp hc).2.trans (volume_le_sites hr L)
  rw [grandCost,hn,one_pow,mul_one,mul_one] at h₂
  have h₃ : 0 ≤ 2*d.toReal*h := by
    have := Sec1.dim_toReal_pos d
    positivity
  have h₄ : 1 ≤ polaronR d U ^ 2 := one_le_pow₀ hr
  have h₅ := le_mul_of_one_le_left (show 0 ≤ (kappaConst d+2) * torusSites d L by positivity) h₄
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h₄)
  linarith only [h₂,h₁,h₅,mul_nonneg (sq_nonneg (polaronR d U)) (sub_nonneg.mpr (h0.trans h₃))]

def doubleCap (d : Dim) (D₀ : Setup) :=
  kappaConst d+2 + Circuit.defectNormCap d D₀.C₀

lemma doubleCap_pos (d : Dim) (D₀ : Setup) : 0 < doubleCap d D₀ := by
  have := Sec1.kappaConst_pos d
  have := Circuit.defectNormCap_pos d D₀.hc
  unfold doubleCap
  positivity

theorem both_doublon_bounds (ha : Applies D₀ U Z) {Y : RotationAt d L}
    (hy : Realization (d := d) Y Z U D₀.C D₀.depth)
    (hr : 1 ≤ polaronR d U) (hm : mZero d U ≤ kappaConst d + 1)
    (hh : h ≤ torusSites d L) (hn : ‖ψ‖ = 1)
    (hc : |grandCost Z U h (Y ψ)| ≤ volume d U L) :
    expect (D d L) ψ ≤ doubleCap d D₀ * volume d U L ∧
    expect (D d L) (Y ψ) ≤ doubleCap d D₀ * volume d U L := by
  have hu' := D₀.hu.trans ha.1
  have hu : 0 < U := by linarith
  have hY := (Y.norm_map ψ).trans hn
  have he := energy_upper hu hr hm hh hY hc
  have he' := he
  rw [realization_expect hy] at he'
  have hsmall : D₀.C/U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [D₀.hu]) hu.le,(div_le_one hu).mpr ha.1⟩
  have hi := Circuit.potential_sub_D_onorm ha.2.2.1 hu' D₀.hc hsmall
  have hj : onorm (d := d) (hubbardModelOp (torusGraph d.toNat L) U -
      (U:ℂ) • D d L) ≤ Circuit.defectNormCap d D₀.C₀ * torusSites d L := by
    have hk : 4 * (d.toNat : ℝ) ≤ Circuit.defectNormCap d D₀.C₀ := by
      have hK := D₀.hc
      have hx : 0 ≤ (Circuit.shortSupportCap d : ℝ) * D₀.C₀ := by positivity
      unfold Circuit.defectNormCap
      linarith only [hx,Nat.cast_nonneg (α := ℝ) d.toNat]
    exact (Circuit.hubbardModelOp_sub_D_onorm d L U).trans
      (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  have bound {x : ℝ} (h : U*x ≤ (kappaConst d+2)*torusSites d L +
      Circuit.defectNormCap d D₀.C₀ * torusSites d L) :
      x ≤ doubleCap d D₀ * volume d U L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sites_by_U hu hr L) (doubleCap_pos d D₀).le)
    rw [← mul_div_assoc,le_div_iff₀' hu,doubleCap,add_mul]
    exact h
  exact ⟨bound ((doublon_upper hn hj).trans (add_le_add he' le_rfl)),
    bound ((doublon_upper hY hi).trans (add_le_add he le_rfl))⟩

end FromZero
