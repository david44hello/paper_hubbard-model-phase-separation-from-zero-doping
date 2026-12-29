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

variable {d : Dim} {U ν : ℝ}

lemma ray_straight {e : ℝ → ℝ} {m r : ℝ} (h : Ray e m r) : Straight e 0 r :=
  ⟨m,0,fun x hx => by rw [h x hx, sub_zero]⟩

/-- The compact contact interval for a supporting line through an interior
point starts at zero. Any longer ray would contradict its maximality. -/
theorem maximal_ray (d : Dim) (hu : 0 < U) (hc : critical d U ∈ Set.Ioc (0:ℝ) 1)
    {m : ℝ} (hr : Ray (hubEnergy d U) m ((1-1/4) * critical d U)) :
    ∃ b : ℝ, 0 < b ∧ IsGreatest (ends d U) b ∧ Ray (hubEnergy d U) m b := by
  obtain ⟨_,cv,ct,h0⟩ := thermodynamicH d hu
  let x := critical d U / 2
  have hx : 0 < x := half_pos hc.1
  have hl : x < (1-1/4) * critical d U := by unfold x; linarith [hc.1]
  have hu' : (1-1/4) * critical d U ≤ 1 := by linarith [hc.2]
  obtain ⟨a,b,ha,_,hxb,hb,⟨n,p,hs⟩,hm⟩ :=
    largest_exists cv ct le_rfl hx hl hu' (ray_straight hr)
  have haz := (hm _ _ le_rfl hx.le hl.le hu' (ray_straight hr)).1.antisymm ha
  subst a
  have hp : p = 0 := by
    have h := hs 0 ⟨le_rfl, hx.le.trans hxb⟩
    rw [h0, mul_zero] at h
    linarith
  subst p
  have hn : n = m := by
    apply mul_right_cancel₀ hx.ne'
    rw [← hr x ⟨hx.le,hl.le⟩, hs x ⟨hx.le,hxb⟩, sub_zero]
  subst n
  have ray : Ray (hubEnergy d U) m b := fun y hy => by rw [hs y hy, sub_zero]
  refine ⟨b,hx.trans_le hxb,⟨⟨⟨hx.le.trans hxb,hb⟩,m,ray⟩,?_⟩,ray⟩
  rintro z ⟨hz,t,ht⟩
  rcases le_total z x with h|h
  · exact h.trans hxb
  · exact (hm _ _ le_rfl hx.le h hz.2 (ray_straight ht)).2

lemma rpow_dim (d : Dim) (U : ℝ) :
    polaronR d U ^ d.toReal = polaronR d U ^ d.toNat := by
  rw [show d.toReal = (d.toNat:ℝ) by cases d <;> norm_num [Dim.toReal, Dim.toNat],
      Real.rpow_natCast]

lemma cutoff_eq (d : Dim) (hu : 0 < U) (ν : ℝ) :
    edge d U ν = (1-ν) * critical d U := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hx := length_vol d hj
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hx
  rw [critical,hx,← mul_assoc]
  rfl

lemma scaled_critical (d : Dim) (hu : 0 < U) :
    polaronR d U ^ d.toNat * critical d U = rhoStarConst d := by
  have hR := HubbardSurface.polaronR_pos d hu
  rw [critical, Real.rpow_neg hR.le, rpow_dim]
  field_simp

lemma eventually_member (h : DensityLaw d) (hn : 0 < ν) (hn' : ν < 1) :
    ∀ᶠ U : ℝ in atTop, (1-ν) * critical d U ∈ ends d U := by
  filter_upwards [h ν hn hn', critical_eventually d] with U hh hc
  exact ⟨⟨mul_nonneg (by linarith) hc.1.le,
    (mul_le_of_le_one_left hc.1.le (by linarith)).trans hc.2⟩,hh.2⟩

theorem sharp_density (h : DensityLaw d) {δ : ℝ → ℝ}
    (hh : ∀ᶠ U in atTop, IsGreatest (ends d U) (δ U)) :
    Tendsto (fun U => polaronR d U ^ d.toNat * δ U) atTop (𝓝 (rhoStarConst d)) := by
  have hr := Sec1.rhoStarConst_pos d
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨ν,hn,hν⟩ := exists_between (lt_min (zero_lt_one : (0:ℝ)<1)
      (div_pos (sub_pos.mpr hc) hr))
    have hν' := (lt_div_iff₀ hr).mp (hν.trans_le (min_le_right _ _))
    filter_upwards [hh, eventually_member h hn (hν.trans_le (min_le_left _ _)),
      eventually_gt_atTop (0:ℝ)] with U hm hi hp
    have hR := HubbardSurface.polaronR_pos d hp
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hm.2 hi)
      (pow_pos hR d.toNat).le)
    rw [mul_left_comm,scaled_critical d hp]
    linarith
  · intro c hc
    obtain ⟨b,hb,hb'⟩ := endpoint d c hc
    filter_upwards [hh,hb',eventually_gt_atTop (0:ℝ)] with U hm hg hp
    obtain ⟨m,hray⟩ := hm.1.2
    obtain ⟨x,hx,hgap⟩ := hg m
    have hR := HubbardSurface.polaronR_pos d hp
    have hj : 0 < exchangeJ U := div_pos (by norm_num) hp
    by_contra! hle
    have hright : x ≤ δ U := hx.2.trans (by
      rw [Real.rpow_neg hR.le, rpow_dim, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
      exact hle)
    rw [hray x ⟨hx.1,hright⟩,sub_self,abs_zero] at hgap
    exact (mul_pos hb hj).not_ge hgap

lemma planar_factor (hu : 0 < U) : Real.sqrt U = 2 * polaronR .d2 U ^ Dim.d2.toNat := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hs : 0 < 2 * polaronR .d2 U ^ Dim.d2.toNat :=
    mul_pos (by norm_num) (pow_pos (HubbardSurface.polaronR_pos .d2 hu) _)
  apply (Real.sqrt_eq_iff_eq_sq hu.le hs.le).2
  rw [mul_pow,← pow_mul, polaronR, ← Real.rpow_mul_natCast hj.le]
  norm_num [Dim.toNat,Dim.toReal]
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using
    (show U = 4 / exchangeJ U from (exchange_of_inverse U).symm)

theorem sharp_of_density (h : DensityLaw d) : SharpLaw d := by
  let P := fun U b m => 0 < b ∧ IsGreatest (ends d U) b ∧ Ray (hubEnergy d U) m b
  have choosePair : ∀ U : ℝ, ∃ b m, (∃ r n, P U r n) → P U b m := by
    intro U
    by_cases he : ∃ r n, P U r n
    · obtain ⟨r,n,hn⟩ := he
      exact ⟨r,n,fun _ => hn⟩
    · exact ⟨0,0,fun hc => (he hc).elim⟩
  choose δ m hm using choosePair
  have hb : ∀ᶠ U : ℝ in atTop, P U (δ U) (m U) := by
    filter_upwards [h (1/4) (by norm_num) (by norm_num),critical_eventually d,
      eventually_gt_atTop (0:ℝ)] with U he hc hu
    obtain ⟨n,hn⟩ := he.2
    obtain ⟨r,hr⟩ := maximal_ray d hu hc hn
    exact hm U ⟨r,n,hr⟩
  have ht := sharp_density h (δ := δ) (hb.mono fun _ hu => hu.2.1)
  refine ⟨m,δ,?_,?_,ht,?_⟩
  · filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with U hh hp
    exact ⟨thermoH d U hp,hh⟩
  · simp_rw [mul_comm (_ ^ 2) (m _)]
    apply limit_of_slopes d (ν := 1/4) (by norm_num) (by norm_num)
    filter_upwards [hb,eventually_member h (ν := 1/4) (by norm_num) (by norm_num),
        eventually_gt_atTop (0:ℝ)] with U hh he hp
    intro x hx
    rw [cutoff_eq d hp] at hx
    rw [hh.2.2 x ⟨hx.1,hx.2.trans (hh.2.1.2 he)⟩, sub_self,abs_zero]
    exact (Real.exp_pos _).le
  · rintro rfl
    apply (ht.const_mul 2).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with U hu
    rw [planar_factor hu,mul_assoc]

theorem corollary_from_line (h : theorem_1_1) : corollary_1_2 := fun d => sharp_of_density (h d)

end FromZero
