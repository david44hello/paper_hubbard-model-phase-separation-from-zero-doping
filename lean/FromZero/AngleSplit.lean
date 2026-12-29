-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GeometricPart
public import FromZero.Support
public import FromZero.Margins
public import ExactHubbard.RampChange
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

/-- Separate the exponential cost of a displacement into its two
squared contributions. When `a ≤ m`, the smallness of `K^2*m`
gives the uniform exponential bound. -/
private lemma exp_sq_split {K δ m a D : ℝ}
    (hs : δ^2 ≤ m + a) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hsmall : K^2 * m ≤ 1) (hD : K*δ ≤ D) :
    Real.exp (K*δ)^2 * δ^2 ≤
      2 * (Real.exp 4 * m + Real.exp (2*D) * a) := by
  rw [sq (Real.exp (K*δ)),← Real.exp_add,mul_add]
  rcases le_total a m with ham|hma
  · have hδ : δ^2 ≤ 2*m := by linarith only [hs,ham]
    have hk : K*δ ≤ 2 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_left hδ (sq_nonneg K),hsmall]
    have he : Real.exp (K*δ + K*δ) ≤ Real.exp 4 :=
      Real.exp_le_exp.mpr (by linarith only [hk])
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul he hδ (sq_nonneg _) (Real.exp_pos _).le
  · have hδ : δ^2 ≤ 2*a := by linarith only [hs,hma]
    have he : Real.exp (K*δ + K*δ) ≤ Real.exp (2*D) :=
      Real.exp_le_exp.mpr (by linarith only [hD])
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul he hδ (sq_nonneg _) (Real.exp_pos _).le

/-- Proposition 5.3 and Lemma 5.2. The squared angle change retains
the sine and noise at the initial endpoint. Only the second contribution
to the squared displacement carries the exponential cost `exp (2*D)`. -/
theorem angle_separate {v v' m a D : ℝ}
    (hK : 1 ≤ G.steep U b c j * (Layout.gap b j / 12))
    (hs : |v'-v|^2 ≤ m + a) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hsmall : G.steep U b c j ^ 2 * m ≤ 1)
    (hD : G.steep U b c j * |v'-v| ≤ D) :
    let t := G.angle U b c j false v
    let t' := G.angle U b c j false v'
    (t'-t)^2 ≤ 64 * G.steep U b c j ^ 2 * (Real.sin t ^ 2 + G.noise U b c j ^ 2) *
      (Real.exp 4 * m + Real.exp (2*D) * a) := by
  intro t t'
  let K := G.steep U b c j
  let δ := |v'-v|
  let η := G.noise U b c j
  have hchange : |t'-t| ≤
      4*K*δ * Real.exp (K*δ) * (Real.sin t + η) :=
    G.angle_change_of_le false hK (le_refl |v'-v|)
  have hsum : (Real.sin t + η)^2 ≤ 2 * (Real.sin t ^ 2 + η^2) := by
    linarith only [sq_nonneg (Real.sin t - η)]
  have hsplit := exp_sq_split (K := K) (δ := δ) hs hm ha hsmall hD
  change (t'-t)^2 ≤ 64 * K^2 * (Real.sin t ^ 2 + η^2) *
    (Real.exp 4 * m + Real.exp (2*D) * a)
  calc
    (t'-t)^2 = |t'-t|^2 := (sq_abs _).symm
    _ ≤ (4*K*δ * Real.exp (K*δ) * (Real.sin t + η))^2 :=
      pow_le_pow_left₀ (abs_nonneg _) hchange 2
    _ = 16 * K^2 * (Real.sin t + η)^2 * (Real.exp (K*δ)^2 * δ^2) := by
      ring
    _ ≤ 16 * K^2 * (2 * (Real.sin t ^ 2 + η^2)) *
        (2 * (Real.exp 4 * m + Real.exp (2*D) * a)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity))
        hsplit (by positivity) (by positivity)
    _ = _ := by ring

/-- Outside the enlarged full window, a displacement of at most `1/8`
keeps both endpoints on the upper plateau of the angle. -/
lemma flat_ends (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) {v v' : ℝ}
    (hv : v < 1/2 ∨ 4 < v) (h : |v'-v| ≤ 1/8) :
    G.angle U b c j false v = G.angle U b c j false v' := by
  have hg : 0 < Layout.gap b j := by
    unfold Layout.gap
    exact mul_pos (by positivity) hb.1
  have hm : Layout.mid b j + Layout.gap b j / 6 ≤ 1/4 := by
    refine (margin_room hb.1 j).trans ?_
    unfold Layout.margin
    linarith only [hb.2,
      mul_nonneg (show 0 ≤ (1/2:ℝ)^j by positivity) hb.1.le]
  have flat (z : ℝ) (hz : |z-v| ≤ 1/8) :
      G.angle U b c j false z = Real.pi / 2 := by
    let r := max (1 - Layout.mid b j - z) (z - 2 - Layout.mid b j)
    have hr : Layout.gap b j / 6 ≤ r := by
      rcases hv with hv|hv
      · refine le_trans ?_ (le_max_left _ _)
        linarith only [hm,hv,(abs_le.mp hz).2]
      · refine le_trans ?_ (le_max_right _ _)
        linarith only [hm,hv,(abs_le.mp hz).1]
    have hs : 0 ≤ G.steep U b c j := Real.sqrt_nonneg _
    have hx : -G.steep U b c j * Layout.gap b j / 12 +
        G.steep U b c j * (r - Layout.gap b j / 12) ≥ 0 := by
      linarith only [mul_nonneg hs (sub_nonneg.mpr hr)]
    change (if r ≤ Layout.gap b j / 12 then _ else _) = _
    rw [ite_eq_right (by linarith only [hr,hg] : ¬r ≤ Layout.gap b j / 12)]
    apply min_eq_left
    rw [Layout.noise,mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hx)
  exact (flat v (by rw [sub_self,abs_zero]; norm_num)).trans (flat v' h).symm

end FromZero.Record
