-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MainProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys

private lemma test_mono {d : Dim} {L : ℕ} [NeZero L] {U : ℝ} {h : ℕ}
    {ρ : Op d L} (hg : IsHubbardGround d L U h ρ)
    (q : ℕ) (O : SetOfSites d L) (z : V d L)
    {P Q : ℝ → Prop} (hPQ : ∀ r, P r → Q r) :
    proportion (d := d) ρ P q O z ≤ proportion (d := d) ρ Q q O z := by
  unfold proportion
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun x _ => ?_
  unfold test
  refine Finset.sum_le_sum fun X _ => ?_
  split
  · rename_i hP
    rw [ite_eq_left (hPQ _ hP)]
  · split <;> [exact basisProb_nonneg hg.1 X; exact le_rfl]

/-- The abstract allows any positive deficit. For ν ≥ 1 the density
restriction permits at most the sector with no missing electrons. -/
theorem spatial_all_deficits (d : Dim) (ν : ℝ) (hn : 0 < ν) :
    ∃ U₀ : ℝ, 0 < U₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ U ≥ U₀, ∀ t ≥ t₀, ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧
      ℓ * polaronR d U = q ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L →
        ∀ h ≤ torusSites d L, holeDensity d L h ≤ (1-ν) * critical d U →
        ∀ ρ : Op d L, IsHubbardGround d L U h ρ →
        ∀ O : SetOfSites d L, Division (d := d) ε q O → Both (d := d) ρ ν ε ℓ U q h O := by
  let v := min ν (1/2)
  have hv : 0 < v := lt_min hn (by norm_num)
  have hv' : v < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hc : 1 - ν ≤ 1 - v := sub_le_sub_left (min_le_left _ _) _
  obtain ⟨U₀,hu,h₀⟩ := spatial_fractions d v hv hv'
  refine ⟨U₀,hu,fun ε he => ?_⟩
  obtain ⟨t₀,ht,ht'⟩ := h₀ ε he
  refine ⟨t₀,ht,fun U hU t hT => ?_⟩
  obtain ⟨ℓ,hl,q,hq,hR,hL⟩ := ht' U hU t hT
  have hp := Sec1.rhoStarConst_pos d
  have hc' : 0 < critical d U :=
    mul_pos hp (Real.rpow_pos_of_pos (HubbardSurface.polaronR_pos d (hu.trans_le hU)) _)
  have hl' := (ht.trans_le hT).trans_le hl.1
  have hle := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ rhoStarConst d * ℓ ^ d.toNat by positivity)
  refine ⟨ℓ,hl,q,hq,hR,?_⟩
  filter_upwards [hL] with L hlarge
  intro inst hev hqL h hb hd ρ hg O ho
  obtain ⟨z,hbad,hrich⟩ := hlarge hev hqL h hb
    (hd.trans (mul_le_mul_of_nonneg_right hc hc'.le)) ρ hg O ho
  refine ⟨z,le_trans (test_mono hg q O z ?_) hbad,
    le_trans hrich (test_mono hg q O z ?_)⟩
  · intro r hr
    exact hr.imp_right fun hh => ⟨hh.1,hh.2.trans hle⟩
  · intro r hr
    exact hle.trans hr

end FromZero
