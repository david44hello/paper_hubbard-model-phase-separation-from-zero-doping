-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Void
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L) {U b c₅ : ℝ} {s : G.Record}
  {X : Occupation d L}

lemma margin_range (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (i : ℕ) :
    0 ≤ Layout.margin b i ∧ Layout.margin b i ≤ 1/4 := by
  have ht := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := i)
  unfold Layout.margin
  refine ⟨mul_nonneg (by linarith) hb.1.le,?_⟩
  nlinarith [hb.1,hb.2,show 0 ≤ (1/2:ℝ)^i by positivity]

lemma mid_bound (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (i : ℕ) :
    Layout.mid b i ≤ 1/4 ∧ Layout.gap b i ∈ Set.Ioc (0:ℝ) (1/8) := by
  have h0 := hb.1
  have hp : Layout.prior b i ≤ 1/4 := by
    unfold Layout.prior
    split
    · linarith [hb.2]
    · exact (margin_range hb _).2
  refine ⟨by unfold Layout.mid; linarith [(margin_range hb i).2],?_⟩
  unfold Layout.gap
  exact ⟨by positivity,(mul_le_of_le_one_left hb.1.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans hb.2.le⟩

lemma full_window {i : ℕ} {v : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (he : Real.cos (G.angle U b c₅ i false v) ≠ 0) :
    v ∈ Set.Icc (1/2:ℝ) 3 := by
  obtain ⟨hm,hg⟩ := mid_bound hb i
  by_contra hbad
  let r := max (1 - Layout.mid b i - v) (v - 2 - Layout.mid b i)
  have hr : 1/4 ≤ r := by
    by_cases h : 1/2 ≤ v
    · have hv : 3 < v := lt_of_not_ge (fun h' => hbad ⟨h,h'⟩)
      exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  have hs : 0 ≤ G.steep U b c₅ i := Real.sqrt_nonneg _
  have hx : -G.steep U b c₅ i * Layout.gap b i / 12 +
      G.steep U b c₅ i * (r - Layout.gap b i / 12) ≥ 0 := by
    linarith only [mul_nonneg hs
      (show 0 ≤ r - Layout.gap b i / 6 by linarith [hg.2])]
  have hangle : G.angle U b c₅ i false v = Real.pi / 2 := by
    change (if r ≤ Layout.gap b i / 12 then _ else _) = _
    rw [ite_eq_right (by linarith [hg.2] : ¬r ≤ Layout.gap b i / 12)]
    apply min_eq_left
    rw [Layout.noise,mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hx)
  exact he (by rw [hangle,Real.cos_pi_div_two])

theorem full_count (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : amp G U b c₅ s X ≠ 0) {i : ℕ} (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) (hf : G.tag s i a = .full) :
    n G X i a ≤ 3 * (rhoStarConst d * G.scale U i ^ d.toNat) := by
  have he := factor_ne_zero G hs hi ha
  rw [hf] at he
  have hw := full_window G (U := U) (c₅ := c₅) (i := i) (v := u G U X i a) hb he
  have hp : 0 < G.scale U i := div_pos
    (Nat.cast_pos.mpr (Nat.mul_pos (G.positive i) G.grid.positive))
    (HubbardSurface.polaronR_pos d hu)
  exact (div_le_iff₀ (mul_pos (Sec1.rhoStarConst_pos d) (pow_pos hp _))).mp hw.2

end FromZero
