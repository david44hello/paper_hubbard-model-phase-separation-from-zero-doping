-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Slope
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {U b : ℝ}

/-- Canonical sides may be restricted to an arbitrary fixed period for each level.
The tolerance here is per site. -/
def FiniteTest (d : Dim) (U p : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ P : ℕ, 0 < P ∧
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → P ∣ L →
      ∀ h ≤ torusSites d L, p * holeDensity d L h - η ≤ hubExcess d U L h

lemma compatible_side {P : ℕ} (hp : 0 < P) (N : ℕ) :
    ∃ n ≥ N, P ∣ side n := by
  have he := Nat.le_mul_of_pos_left (N+2) hp
  refine ⟨P*(N+2)-2, by omega, 2*(N+2),?_⟩
  unfold side
  rw [← mul_assoc, mul_comm P 2, mul_assoc]
  omega

theorem limiting_test (hu : 0 < U) {p : ℝ} (ht : FiniteTest d U p)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : p * x ≤ hubEnergy d U x := by
  by_contra! bad
  let η := (p*x - hubEnergy d U x)/2
  have he : 0 < η := half_pos (sub_pos.mpr bad)
  obtain ⟨P,hp,hP⟩ := ht η he
  have hlim := limit_rounded_hub (thermoH d U hu) hx
  have hden := (density_rounded d hx.1).const_mul p
  have hl := hlim.eventually_lt (hden.sub_const η)
    (by dsimp [η]; linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.and (side_top.eventually hP))
  obtain ⟨n,hn,hdiv⟩ := compatible_side hp N
  exact (hN n hn).1.not_ge ((hN n hn).2 (side_size n) hdiv _ (rounded_le d hx n))

/-- A real hole pays a positive fraction of the gap, up to a charge
error that tends to zero with depth. All constants are fixed before k. -/
def Gain (d : Dim) (U b m : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
    ∀ k, FiniteTest d U (initial d U + c * min (gapCost d U b m) 1 - a k)

theorem gap_zero (hu : 0 < U) (hi : HasDerivWithinAt (hubEnergy d U) (initial d U)
    (Set.Ici 0) 0) {m : ℝ} (hg : 0 ≤ gapCost d U b m) (hb : Gain d U b m) :
    gapCost d U b m = 0 := by
  obtain ⟨c,hc,a,ha,hk⟩ := hb
  apply gap_vanishes (hubEnergy_zero d U) hi zero_lt_one hg hc
  intro x hx
  have ht := ((ha.const_sub (initial d U + c * min (gapCost d U b m) 1)).mul_const x)
  rw [sub_zero] at ht
  exact le_of_tendsto ht (Eventually.of_forall fun k => limiting_test hu (hk k) ⟨hx.1.le,hx.2⟩)

/-- A supporting slope at the target density, in the original units. -/
def Contact (d : Dim) (U b m : ℝ) :=
  Supports (hubEnergy d U) ((1-8*b)*critical d U) m

theorem contact_order (hu : 0 < U) (hi : HasDerivWithinAt (hubEnergy d U) (initial d U)
    (Set.Ici 0) 0) {m : ℝ} (h : Contact d U b m)
    (hx : (1-8*b)*critical d U ∈ Set.Ioc (0:ℝ) 1) :
    initial d U ≤ m := by
  have h0 := h 0 ⟨le_rfl,zero_le_one⟩
  rw [hubEnergy_zero] at h0
  have hlo := initial_support hu hi _ ⟨hx.1.le,hx.2⟩
  apply le_of_mul_le_mul_right _ hx.1
  linarith only [h0,hlo]

theorem line_of_gain (hu : 0 < U) (hi : HasDerivWithinAt (hubEnergy d U) (initial d U)
    (Set.Ici 0) 0) {m : ℝ} (h : Contact d U b m)
    (hb : 0 < b) (hx : (1-8*b)*critical d U ∈ Set.Ioc (0:ℝ) 1)
    (hgain : Gain d U b (polaronR d U ^ 2 * m)) :
    Ray (hubEnergy d U) (initial d U) ((1-8*b)*critical d U) := by
  have hs := contact_order hu hi h hx
  have hr := Sec1.rhoStarConst_pos d
  have hp := HubbardSurface.polaronR_pos d hu
  have he : gapCost d U b (polaronR d U ^ 2 * m) =
      polaronR d U ^ 2 * (m - initial d U) * (6*b) * rhoStarConst d := by
    unfold gapCost mZero initial
    ring
  have hnon : 0 ≤ gapCost d U b (polaronR d U ^ 2 * m) := by
    rw [he]
    have := sub_nonneg.mpr hs
    positivity
  have hz := gap_zero hu hi hnon hgain
  rw [he] at hz
  have hm : m = initial d U := hs.eq_or_lt.elim Eq.symm fun hlt => by
    have := sub_pos.mpr hlt
    exact False.elim ((by positivity : 0 < polaronR d U ^ 2 * (m-initial d U) *
      (6*b) * rhoStarConst d).ne' hz)
  subst m
  obtain ⟨_,hv,_,hzero⟩ := thermodynamicH d hu
  have hend := h 0 ⟨le_rfl,zero_le_one⟩
  rw [hzero] at hend
  have hlo := initial_support hu hi _ ⟨hx.1.le,hx.2⟩
  have hcontact := chord (p := 0) (m := initial d U) hv ⟨le_rfl,zero_le_one⟩
    ⟨hx.1.le,hx.2⟩ hx.1.le
    (fun y hy => by simpa using initial_support hu hi y hy) (by simp [hzero])
    (by linarith only [hend,hlo])
  exact fun x hx => by simpa using hcontact x hx

def GainLaw (d : Dim) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∀ᶠ U : ℝ in atTop,
    ∀ m, Contact d U b m → Gain d U b (polaronR d U ^ 2 * m)

theorem linear_of_gain (hg : GainLaw d) : DensityLaw d := by
  intro ν hn _
  obtain ⟨b₀,hb₀,hg⟩ := hg
  let b := min b₀ (ν/8)
  have hb : b ∈ Set.Ioc (0:ℝ) b₀ :=
    ⟨lt_min hb₀.1 (by positivity),min_le_left _ _⟩
  have hs := hb.2.trans_lt hb₀.2
  have hn' : 8*b ≤ ν := by linarith only [show b ≤ ν/8 from min_le_right _ _]
  filter_upwards [hg b hb,initial_exists d,critical_eventually d,
      eventually_gt_atTop (0:ℝ)] with U hg hi hc hu
  have hx : (1-8*b)*critical d U ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨mul_pos (by linarith) hc.1,?_⟩
    exact (mul_lt_of_lt_one_left hc.1 (by linarith [hb.1])).trans_le hc.2
  obtain ⟨hl,cv,_,_⟩ := thermodynamicH d hu
  obtain ⟨m,hm⟩ := support_exists cv hx
  have he := line_of_gain hu hi (b := b) (m := m) hm hb.1 ⟨hx.1,hx.2.le⟩ (hg m hm)
  exact ⟨hl,initial d U,fun x h => he x ⟨h.1,h.2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hn']) hc.1.le)⟩⟩

theorem main_of_gain (h : ∀ d, GainLaw d) : theorem_1_1 := fun d => linear_of_gain (h d)

end FromZero
