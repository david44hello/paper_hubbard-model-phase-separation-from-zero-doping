-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MainClaims
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- Uniform convergence along all the finite sectors of the closed segment. -/
theorem uniform_sector {d : Dim} {U m r η : ℝ}
    (he : HasLimit d (hubExcess d U) (hubEnergy d U))
    (hr : r ≤ 1) (ha : Ray (hubEnergy d U) m r) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      holeDensity d L h ≤ r →
      |hubExcess d U L h - m * holeDensity d L h| ≤ η := by
  by_contra hc
  have hf : ∀ n : ℕ, ∃ L h : ℕ, n + 1 ≤ L ∧ IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
      holeDensity d L h ≤ r ∧ η < |hubExcess d U L h - m * holeDensity d L h| := by
    intro n
    by_contra hn
    apply hc
    filter_upwards [eventually_ge_atTop (n + 1)] with L hL hev h hh hd
    by_contra hbad
    exact hn ⟨L, h, hL, hev, hh, hd, not_le.mp hbad⟩
  choose L h hL hev hh hd hbad using hf
  have hm : ∀ n, holeDensity d (L n) (h n) ∈ Set.Icc (0:ℝ) r := by
    intro n
    have : NeZero (L n) := ⟨by have := hL n; omega⟩
    exact ⟨(holeDensity_mem_Icc d (hh n)).1, hd n⟩
  obtain ⟨y, hy, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq hm
  have hl' : Tendsto (fun n => holeDensity d (L (φ n)) (h (φ n))) atTop (𝓝 y) := hl
  have hLt : Tendsto (fun n => L (φ n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    have h₁ : n ≤ φ n := hφ.le_apply
    have h₂ := hL (φ n)
    change n ≤ L (φ n)
    omega
  have he' : Tendsto (fun n => hubExcess d U (L (φ n)) (h (φ n))) atTop
      (𝓝 (hubEnergy d U y)) :=
    he y ⟨hy.1, hy.2.trans hr⟩ (fun n => L (φ n)) (fun n => h (φ n))
      (fun n => ⟨hev (φ n), hh (φ n)⟩) hLt hl'
  have hz := (he'.sub (hl'.const_mul m)).abs
  have hle := ge_of_tendsto hz (Eventually.of_forall fun n => (hbad (φ n)).le)
  rw [ha y hy, sub_self, abs_zero] at hle
  exact absurd hη (not_lt.mpr hle)

end FromZero
