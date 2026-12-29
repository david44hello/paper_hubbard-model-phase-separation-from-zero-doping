-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ThinCharge
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

def thinConstant (d : Dim) (w : ℝ) :=
  3 * rhoStarConst d * 3^d.toNat + rhoStarConst d * w^d.toNat +
    rhoStarConst d * (w^d.toNat)^2 + 2 * w^(d.toNat+2) + 3^d.toNat * (1+w^d.toNat)

lemma thinConstant_pos (d : Dim) {w : ℝ} (hw : 0 < w) : 0 < thinConstant d w := by
  have h := Sec1.rhoStarConst_pos d
  unfold thinConstant
  positivity

lemma thick_term (hu : 0 < U) (s : G.Record) (X : Occupation d L) :
    (∑ _z ∈ F G s ∩ thick G (N G s) (G.mult G.k),
      3*(rhoStarConst d * G.scale U 0 ^ d.toNat)) ≤
      3 * rhoStarConst d * 3^d.toNat * G.scale U G.k ^ d.toNat * P G U s X := by
  have h := boundary_volume G hu s X (G.mult G.k)
  have hp : 0 ≤ P G U s X := pay_nonnegative G hu _ _ _
  have hρ := Sec1.rhoStarConst_pos d
  have hw := unit_volume_pos G hu 0
  have hℓ : G.scale U G.k = (G.mult G.k:ℝ) * G.scale U 0 := by
    simp [Layout.scale,Layout.sideAt,G.base,mul_div_assoc]
  have hr : ((2*G.mult G.k+1:ℕ):ℝ) ≤ 3 * (G.mult G.k:ℝ) := by
    exact_mod_cast (show 2*G.mult G.k+1 ≤ 3*G.mult G.k by have := G.positive G.k; omega)
  have ht := h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _) hp)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ 3*(rhoStarConst d * G.scale U 0 ^ d.toNat))).trans_eq ?_
  rw [hℓ,mul_pow,mul_pow]
  ring

lemma smallCells_sum (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hw : 1 ≤ G.scale U 0) {w : ℝ} (hw' : G.scale U 0 ≤ w)
    (hx : amp G U b c₅ s X ≠ 0) (ha : allowed (defects (d := d) X)) :
    ∑ z ∈ corners d L G.q, smallCells G s X U z ≤
      thinConstant d w * G.scale U G.k ^ d.toNat * (P G U s X + Jcost G U b c₅ s X) := by
  have hρ := Sec1.rhoStarConst_pos d
  have h₀ := unit_volume_pos G hu 0
  have h₁ := h₀.trans_le hw'
  have hp : 0 ≤ P G U s X := pay_nonnegative G hu _ _ _
  have hj := J_nonnegative G hu b c₅ s X
  have hℓ : 1 ≤ G.scale U G.k ^ d.toNat := by
    apply one_le_pow₀
    have hh : G.scale U G.k = (G.mult G.k:ℝ) * G.scale U 0 := by
      simp [Layout.scale,Layout.sideAt,G.base,mul_div_assoc]
    rw [hh]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast G.positive G.k) hw
  have hF : F G s ∩ thick G (N G s) (G.mult G.k) ⊆ G.centers 0 :=
    Finset.inter_subset_left.trans Finset.sdiff_subset
  have hc (P : Mark → Prop) : cells G s P ⊆ G.centers 0 := Finset.filter_subset _ _
  have hm : mixed G s ⊆ G.centers 0 := hc _
  have ho : occupied G s ⊆ G.centers 0 := hc _
  have hv : voids G s ⊆ G.centers 0 := hc _
  rw [← base_corners]
  simp only [smallCells,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hF,Finset.inter_eq_right.mpr hm,Finset.inter_eq_right.mpr ho,
    Finset.inter_eq_right.mpr hv]
  refine (add_le_add (add_le_add (add_le_add (thick_term G hu s X) (mixed_bound G hu s X))
    (occupied_bound G hu hb hx)) (void_smooth G hu hx ha)).trans ?_
  let T := G.scale U G.k ^ d.toNat * (P G U s X + Jcost G U b c₅ s X)
  have hP : P G U s X ≤ T := (le_add_of_nonneg_right hj).trans
    (le_mul_of_one_le_left (add_nonneg hp hj) hℓ)
  have hJ : Jcost G U b c₅ s X ≤ T := (le_add_of_nonneg_left hp).trans
    (le_mul_of_one_le_left (add_nonneg hp hj) hℓ)
  have hK : G.scale U G.k ^ d.toNat * P G U s X ≤ T :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hj) (zero_le_one.trans hℓ)
  rw [mul_assoc (thinConstant d w),thinConstant,add_mul,add_mul,add_mul,add_mul]
  rw [mul_assoc (3 * rhoStarConst d * 3^d.toNat),← add_assoc (c := 3^d.toNat * (1+G.scale U 0^d.toNat) * P G U s X)]
  gcongr

def topEvents (X : Occupation d L) (r : ℝ) :=
  ∑ a ∈ G.centers G.k, ind (r ≤ n G X G.k a)

theorem top_counts (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : s ∈ leaves G) (hx : amp G U b c₅ s X ≠ 0)
    {h : ℕ} (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h)
    {r : ℝ} (hr : 0 < r) :
    let H := richSize G U b
    let p := ∑ z ∈ corners d L G.q, smallCells G s X U z
    r * (topEvents G X r - topEvents G X H) ≤ p ∧
    (h:ℝ) - 3*(rhoStarConst d * G.scale U G.k ^ d.toNat) * topEvents G X H ≤ p := by
  dsimp only
  have ht (a) (ha : a ∈ G.centers G.k) := top_charge G hu hb hs hx ha
  have hn : (h:ℝ) = ∑ a ∈ G.centers G.k, n G X G.k a := by
    rw [← n_sum G hh hX,base_corners,decompose_corners G _ le_rfl]
    exact Finset.sum_congr rfl fun a _ => (n_subdivision G G.k a).symm
  rw [decompose_corners G _ le_rfl]
  unfold topEvents
  constructor
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have hp := Finset.sum_nonneg (s := G.baseSet G.k a) fun z _ => smallCells_pos G hu s X z
    unfold ind
    split_ifs with h₁ h₂ h₃
    · simpa using hp
    · simpa using h₁.trans ((ht a ha).1 (lt_of_not_ge h₂))
    · linarith
    · simpa using hp
  · rw [hn,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have hh' := (ht a ha).2
    rw [sub_le_iff_le_add',ind]
    simpa only [mul_ite,mul_one,mul_zero] using hh'

end FromZero
