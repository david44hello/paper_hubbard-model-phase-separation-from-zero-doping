-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PadEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
variable {d : Dim} {U η : ℝ}

theorem slope_limit (h : DensityLaw d) :
    Tendsto (mZero d) atTop (𝓝 (kappaConst d)) := by
  obtain ⟨m,δ,hh,hm,_⟩ := sharp_of_density h
  apply hm.congr'
  filter_upwards [hh] with u hu
  change polaronR d u ^ 2 * m u = polaronR d u ^ 2 * initial d u
  rw [ray_slope hu.2.1 hu.2.2.2]

theorem slope_bounds (h : DensityLaw d) :
    ∀ᶠ U : ℝ in atTop, mZero d U ∈ Set.Icc (0:ℝ) (kappaConst d + 1) ∧
      0 ≤ initial d U := by
  have ht := slope_limit h
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually
    (Ioo_mem_nhds (Sec1.kappaConst_pos d) (lt_add_one _))] with U hu hm
  have hpos := HubbardSurface.polaronR_pos d hu
  exact ⟨⟨hm.1.le,hm.2.le⟩, (pos_of_mul_pos_right
    (show 0 < polaronR d U ^ 2 * initial d U from hm.1) (sq_nonneg _)).le⟩

/-- The supporting line at zero gives a volume-uniform lower bound,
including sectors outside the linearity interval. -/
theorem all_sector_floor (hu : 0 < U)
    (hi : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      initial d U * holeDensity d L h - η ≤ hubExcess d U L h := by
  by_contra hc
  have hf : ∀ n : ℕ, ∃ L h : ℕ, n + 1 ≤ L ∧ IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
      hubExcess d U L h < initial d U * holeDensity d L h - η := by
    intro n
    by_contra hn
    apply hc
    filter_upwards [eventually_ge_atTop (n + 1)] with L hL hev h hh
    exact le_of_not_gt fun hb => hn ⟨L,h,hL,hev,hh,hb⟩
  choose L h hL hev hh hbad using hf
  have hm : ∀ n, holeDensity d (L n) (h n) ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    have : NeZero (L n) := ⟨by have := hL n; omega⟩
    exact holeDensity_mem_Icc d (hh n)
  obtain ⟨y,hy,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hm
  have hl' : Tendsto (fun n => holeDensity d (L (φ n)) (h (φ n))) atTop (𝓝 y) := hl
  have hLt : Tendsto (fun n => L (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ φ n from hφ.le_apply).trans
      ((Nat.le_succ _).trans (hL (φ n)))) tendsto_id
  have he := thermoH d U hu y hy (fun n => L (φ n)) (fun n => h (φ n))
    (fun n => ⟨hev (φ n),hh (φ n)⟩) hLt hl'
  have hle := le_of_tendsto_of_tendsto' he ((hl'.const_mul (initial d U)).sub_const η)
    fun n => (hbad (φ n)).le
  linarith only [hle,hη,initial_support hu hi y hy]

def tiltRate (d : Dim) (U : ℝ) := 2*d.toReal - initial d U

lemma tiltRate_eq (d : Dim) (hu : 0 < U) :
    tiltRate d U = 2*d.toReal - mZero d U / polaronR d U ^ 2 := by
  have h := HubbardSurface.polaronR_pos d hu
  change _ = 2*d.toReal - polaronR d U ^ 2 * initial d U / polaronR d U ^ 2
  rw [mul_div_cancel_left₀ _ (by positivity)]
  rfl

def rawFloor (d : Dim) (U η : ℝ) (L : ℕ) := (rawE d U 0 - η) * torusSites d L

theorem raw_floor (hu : 0 < U)
    (hi : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (he : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      rawFloor d U η L ≤ rawH d L U h + tiltRate d U * h := by
  filter_upwards [all_sector_floor hu hi (half_pos he),bulk_zero_limit d hu (half_pos he)]
    with L hl hb
  intro inst hev h hh
  have hN := torusSites_pos_real d (L := L)
  have hw := hl hev h hh
  rw [hubExcess_eq_rawHub,rawHub_eq] at hw
  have h₁ := mul_le_mul_of_nonneg_right hw hN.le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp (hb hev)).1 hN.le
  rw [holeDensity] at h₁
  simp only [sub_mul,mul_assoc,div_mul_cancel₀ _ hN.ne'] at h₁ h₂
  rw [rawFloor,rawH,torusE_eq,tiltRate]
  linarith only [h₁,h₂]

theorem raw_floor_both (hu : 4*d.toReal ≤ U) (hs : 0 ≤ initial d U) {L : ℕ} [NeZero L]
    {h : ℕ} (hp : rawFloor d U η L ≤ rawH d L U h + tiltRate d U * h) :
    rawFloor d U η L ≤ rawH d L U h + U*h - tiltRate d U * h := by
  have hle : 2*tiltRate d U ≤ U := by unfold tiltRate; linarith
  linarith only [hp,mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) h)]

end FromZero
