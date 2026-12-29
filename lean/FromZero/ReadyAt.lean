-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BoundSetup
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ}

/-- The square root of the level scale supplies the missing half power
in the steepness. All three factors in the angle coefficient are at most one. -/
lemma steep_mul_sqrt_scale_le (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (h₀ : 0 ≤ G.scale U 0) (hj : 0 ≤ G.scale U j) :
    G.steep U b c j * Real.sqrt (G.scale U j) ≤
      G.scale U 0 * G.scale U j ^ d.toNat := by
  have hg₀ : 0 ≤ Layout.gap b j := by
    unfold Layout.gap
    exact mul_nonneg (by positivity) hb.1.le
  have hg₁ : Layout.gap b j ≤ 1 := by
    unfold Layout.gap
    exact (mul_le_of_le_one_left hb.1.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans (hb.2.trans (by norm_num))
  have hc₀ := hc.1
  have hdy : c * (1/2:ℝ)^(j+1) ≤ c :=
    mul_le_of_le_one_right hc₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have ha : c * (1/2:ℝ)^(j+1) * Layout.gap b j ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hg₁).trans (hdy.trans hc.2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Layout.steep,Real.sq_sqrt (by positivity),Real.sq_sqrt hj]
  calc
    _ ≤ 1 * G.scale U j ^ (2*d.toNat-1) * G.scale U 0 ^ 2 * G.scale U j :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha (pow_nonneg hj _)) (sq_nonneg _)) hj
    _ = _ := by
      rw [one_mul,mul_right_comm,← pow_succ,
        Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ 2*d.toNat),
        Nat.mul_comm 2 d.toNat,pow_mul,mul_pow,mul_comm]

/-- The normalized slope is controlled by the square root of any upper
bound on the base scale, uniformly over all larger level scales. -/
lemma steep_div_width_le {s : ℝ} (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (h₀ : 0 < G.scale U 0) (h₀j : G.scale U 0 ≤ G.scale U j)
    (hs : G.scale U 0 ≤ s) :
    G.steep U b c j / width G U j ≤ Real.sqrt s / rhoStarConst d := by
  have hj := h₀.trans_le h₀j
  have hρ := Sec1.rhoStarConst_pos d
  have hp := pow_pos hj d.toNat
  have hroot : G.scale U 0 ≤ Real.sqrt s * Real.sqrt (G.scale U j) := by
    calc
      _ = Real.sqrt (G.scale U 0) * Real.sqrt (G.scale U 0) :=
        (Real.mul_self_sqrt h₀.le).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hs) (Real.sqrt_le_sqrt h₀j)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [width,div_le_iff₀ (mul_pos hρ hp),← mul_assoc,div_mul_cancel₀ _ hρ.ne']
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hj)
  rw [mul_right_comm (Real.sqrt s)]
  exact (steep_mul_sqrt_scale_le hb hc h₀.le hj.le).trans
    (mul_le_mul_of_nonneg_right hroot hp.le)

/-- At base scale at least one, the grid side dominates the polaron
radius. Both roughness estimates therefore hold uniformly in the layout
for any fixed multiplier K. -/
lemma rough_eventual (d : Dim) (r : ℕ) (M K : ℝ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ U : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (G : Layout d L),
      1 ≤ G.scale U 0 → C ≤ (G.q:ℝ) ∧
        K^2 * (M * rough r G) ≤ 1 ∧ M * rough r G ≤ (1/1000)^2 := by
  have hR : Tendsto (polaronR d) atTop atTop := by
    have ht := (FixedU.size_large d).comp FixedU.small_exchange
    exact ht.congr (fun U => by
      simp [Function.comp_apply,show 4 / exchangeJ U = U from exchange_of_inverse U])
  have hdiv : Tendsto (fun t : ℝ => 16*(r:ℝ)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrough : Tendsto (fun t : ℝ => M * ((16*(r:ℝ)/t)^2 * (r:ℝ)))
      atTop (𝓝 0) := by
    simpa using ((hdiv.pow 2).mul_const (r:ℝ)).const_mul M
  have hscaled := hrough.const_mul (K^2)
  rw [mul_zero] at hscaled
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((hscaled.eventually_le_const zero_lt_one).and
      (hrough.eventually_le_const (by norm_num : (0:ℝ) < (1/1000)^2)))
  filter_upwards [hR.eventually_ge_atTop C,hR.eventually_ge_atTop T] with U hUC hUT
  intro L _ G hs
  have hq : polaronR d U ≤ (G.q:ℝ) := by
    rw [Layout.scale,Layout.sideAt,G.base,one_mul,
      le_div_iff₀ (hC.trans_le hUC),one_mul] at hs
    exact hs
  exact ⟨hUC.trans hq,hT _ (hUT.trans hq)⟩

/-- Lemma 5.2. First choose the base scale to control the gap and the
excursion. Then choose U to control the roughness with the resulting
uniform bound on the normalized slope. Both choices are independent
of the depth and of the torus. -/
theorem ready_eventual (d : Dim) (r : ℕ) {M C b c : ℝ} (hm : 0 < M) (hC : 0 < C)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hc : c ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, G.growth U →
    G.scale U 0 ∈ Set.Icc S (S+1) → C ≤ (G.q:ℝ) ∧ ∀ j ≤ G.k, readyAt G r U b c M S j := by
  have hρ := Sec1.rhoStarConst_pos d
  have hE : 0 ≤ excursionBound r M := Real.sqrt_nonneg _
  have hb₈₀ : 0 < b/80 := div_pos hb.1 (by norm_num)
  have hlim : Tendsto (fun S : ℝ => excursionBound r M / rhoStarConst d / S)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Layout.steep_large (d := d) hb.1 hc.1,
    hlim.eventually_le_const hb₈₀] with S hS hlarge hsmall
  filter_upwards [rough_eventual d r M (Real.sqrt (S+1) / rhoStarConst d) hC]
    with U hU
  intro L _ G hg hs
  have h₀ : 1 ≤ G.scale U 0 := hS.trans hs.1
  obtain ⟨hq,hscaled,hrough⟩ := hU L G h₀
  refine ⟨hq,fun j hj => ?_⟩
  have h₀j : G.scale U 0 ≤ G.scale U j :=
    (le_self_pow₀ h₀ (pow_ne_zero j (by decide : (10:ℕ) ≠ 0))).trans
      (G.scale_ge_pow (zero_le_one.trans h₀) hg hj)
  have hj₁ := h₀.trans h₀j
  have hp : S ≤ G.scale U j ^ d.toNat :=
    (hs.1.trans h₀j).trans
      (le_self_pow₀ hj₁ (by cases d <;> decide : d.toNat ≠ 0))
  have he : excursionBound r M / width G U j ≤ b/80 := by
    rw [width,← div_div]
    exact (div_le_div_of_nonneg_left (div_nonneg hE hρ.le)
      (zero_lt_one.trans_le hS) hp).trans hsmall
  have he₈ : excursionBound r M / width G U j ≤ 1/8 :=
    he.trans ((div_le_self hb.1.le (by norm_num : (1:ℝ) ≤ 80)).trans hb.2)
  have hslope := steep_div_width_le hb hc (zero_lt_one.trans_le h₀) h₀j hs.2
  refine ⟨h₀,h₀j,?_,he₈,he,?_,?_,hrough⟩
  · rw [← mul_div_assoc,le_div_iff₀ (by norm_num),one_mul]
    exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 12) hj₁).trans
      (hlarge U L G hs.1 hg j hj)
  · calc
      _ = G.steep U b c j / width G U j * excursionBound r M := by
        rw [← mul_div_assoc,div_mul_eq_mul_div]
      _ ≤ Real.sqrt (S+1) / rhoStarConst d * excursionBound r M :=
        mul_le_mul_of_nonneg_right hslope hE
      _ = responseBound d r M (S+1) := by
        rw [responseBound,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]
  · have hw : 0 < width G U j :=
      mul_pos hρ (pow_pos (zero_lt_one.trans_le hj₁) d.toNat)
    have ht : 0 ≤ G.steep U b c j := Real.sqrt_nonneg _
    have hr : 0 ≤ M * rough r G := by
      unfold rough
      positivity
    calc
      _ = (G.steep U b c j / width G U j)^2 * (M * rough r G) := by
        rw [← mul_div_assoc,div_pow,div_mul_eq_mul_div]
      _ ≤ (Real.sqrt (S+1) / rhoStarConst d)^2 * (M * rough r G) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg ht hw.le) hslope 2) hr
      _ ≤ 1 := hscaled

end FromZero.Record
