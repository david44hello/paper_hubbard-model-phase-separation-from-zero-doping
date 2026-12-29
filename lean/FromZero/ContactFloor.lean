-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ProjectedTarget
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

open Leaf
variable {D₀ : Setup} {b m η : ℝ}

def pricePerSite (d : Dim) (U b m : ℝ) :=
  pressure d U b m / (polaronR d U ^ 2 * polaronR d U ^ d.toNat)

lemma site_support (hu : 0 < U) (hm : supportAt d U b m)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    m / polaronR d U ^ 2 * z - pricePerSite d U b m ≤ hubEnergy d U z := by
  have hr := HubbardSurface.polaronR_pos d hu
  let V := polaronR d U ^ d.toNat
  have hv : 0 < V := pow_pos hr _
  have hy : V*z ∈ Set.Icc (0:ℝ) V :=
    ⟨mul_nonneg hv.le hz.1,mul_le_of_le_one_right hv.le hz.2⟩
  have h := hm.2 _ hy
  rw [show scaled d U (V*z) = polaronR d U ^ 2 * V * hubEnergy d U z by
    rw [scaled,mul_right_comm V z,show V * polaronR d U ^ (-d.toReal) = 1 from
      inverse_volume d hu,one_mul]] at h
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hr 2) hv)
  change _ * (_ - pressure d U b m / (polaronR d U ^ 2 * V)) ≤ _
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
  have he : polaronR d U ^ 2 * V * (m / polaronR d U ^ 2 * z) = m * (V*z) := by
    field_simp
  rw [he,Leaf.pressure]
  linarith only [h]

lemma all_sector_support (hu : 0 < U)
    (hm : supportAt d U b m)
    (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      m / polaronR d U ^ 2 * holeDensity d L h - pricePerSite d U b m - η ≤ hubExcess d U L h := by
  by_contra hc
  have hf : ∀ n : ℕ, ∃ L h : ℕ, n + 1 ≤ L ∧ IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
      hubExcess d U L h < m / polaronR d U ^ 2 * holeDensity d L h - pricePerSite d U b m - η := by
    intro n
    by_contra hn
    apply hc
    filter_upwards [eventually_ge_atTop (n + 1)] with L hL hev h hh
    exact le_of_not_gt fun hb => hn ⟨L,h,hL,hev,hh,hb⟩
  choose L h hL hev hh hbad using hf
  have hmem : ∀ n, holeDensity d (L n) (h n) ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    have : NeZero (L n) := ⟨by have := hL n; omega⟩
    exact holeDensity_mem_Icc d (hh n)
  obtain ⟨y,hy,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hmem
  have hl' : Tendsto (fun n => holeDensity d (L (φ n)) (h (φ n))) atTop (𝓝 y) := hl
  have hLt : Tendsto (fun n => L (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ φ n from hφ.le_apply).trans
      ((Nat.le_succ _).trans (hL (φ n)))) tendsto_id
  have he := thermoH d U hu y hy (fun n => L (φ n)) (fun n => h (φ n))
    (fun n => ⟨hev (φ n),hh (φ n)⟩) hLt hl'
  have hle := le_of_tendsto_of_tendsto' he (((hl'.const_mul (m / polaronR d U ^ 2)).sub_const (pricePerSite d U b m)).sub_const η)
    fun n => (hbad (φ n)).le
  linarith only [hle,hη,site_support hu hm hy]


def contactRate (d : Dim) (U m : ℝ) := 2*d.toReal - m / polaronR d U ^ 2

lemma raw_contact (hu : 0 < U) (hm : supportAt d U b m) (he : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      rawFloor d U (pricePerSite d U b m + η) L ≤ rawH d L U h + contactRate d U m * h := by
  filter_upwards [all_sector_support hu hm (half_pos he),bulk_zero_limit d hu (half_pos he)]
    with L hl hb
  intro inst hev h hh
  have hN := torusSites_pos_real d (L := L)
  have hw := hl hev h hh
  rw [hubExcess_eq_rawHub,rawHub_eq] at hw
  have h₁ := mul_le_mul_of_nonneg_right hw hN.le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp (hb hev)).1 hN.le
  rw [holeDensity] at h₁
  simp only [sub_mul,mul_assoc,div_mul_cancel₀ _ hN.ne'] at h₁ h₂
  rw [rawFloor,rawH,torusE_eq,contactRate]
  linarith only [h₁,h₂]

end FromZero.Patch
