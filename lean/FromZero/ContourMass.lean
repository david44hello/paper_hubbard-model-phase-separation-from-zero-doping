-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourSetup
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

private lemma base_u_nonnegative (hu : 0 < U) (X : Occupation d L) (x : V d L) :
    0 ≤ u G U X 0 x :=
  div_nonneg (n_nonnegative G X 0 x)
    (mul_nonneg (Sec1.rhoStarConst_pos d).le
      (pow_nonneg (unit_volume_pos G hu 0).le _))

/-- The normalized density of a block is the average of its base densities. -/
private lemma density_subdivision (hu : 0 < U) (hi : i ≤ G.k) (x : V d L) :
    (∑ z ∈ G.baseSet i x, u G U X 0 z) =
      ∑ _z ∈ G.baseSet i x, u G U X i x := by
  have hp := mul_pos (Sec1.rhoStarConst_pos d)
    (pow_pos (unit_volume_pos G hu 0) d.toNat)
  change (∑ z ∈ G.baseSet i x,
    n G X 0 z / (rhoStarConst d * G.scale U 0 ^ d.toNat)) = _
  rw [← Finset.sum_div,← n_subdivision G i x,base_mass G hu hi x,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => mul_div_cancel_left₀ _ hp.ne'

/-- Both few tags carry the cosine of the mixed-cell ramp. -/
private lemma few_density_le (hb : 0 < b) (hX : amp G U b c t X ≠ 0)
    (hx : x ∈ few G t) : u G U X 0 x ≤ b/4 := by
  have h : x ∈ G.centers 0 ∧ (G.tag t 0 x = .low ∨ G.tag t 0 x = .negative) := by
    unfold few occupied voids at hx
    rw [Finset.mem_union,in_cells,in_cells] at hx
    exact hx.elim (fun h => ⟨h.1,.inl h.2⟩) (fun h => ⟨h.1,.inr h.2⟩)
  have he := factor_ne_zero G hX (Nat.zero_le _) h.1
  by_contra! hgt
  have hlarge : 1 ≤ 8 * u G U X 0 x / b - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hb]
    linarith only [hgt]
  have hsat : ramp (8 * u G U X 0 x / b - 1) = Real.pi/2 := by
    rw [ramp,min_eq_left (hlarge.trans (le_max_right _ _)),mul_one]
  rcases h.2 with h|h <;> simp [Labels.factor,h,hsat] at he

/-- The two additive estimates at a common margin. The upper estimate
uses only the mixed-cell component of the payment. -/
private def massSums (U w : ℝ) (t : G.Record) (X : Occupation d L)
    (Q : SetOfSites d L) : Prop :=
  (∑ z ∈ Q, if z ∈ F G t then 1-w else 0) ≤
    (∑ z ∈ Q, u G U X 0 z) ∧
  (∑ z ∈ Q, u G U X 0 z) ≤
    ∑ z ∈ Q, ((if z ∈ F G t then 2+w else 1/4) +
      (if z ∈ mixed G t then 1 + u G U X 0 z else 0))

/-- A full terminal block satisfies both estimates by its own angle
window, even when its base cells have not been read individually. -/
private lemma full_mass_sums (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hX : amp G U b c t X ≠ 0) {w : ℝ}
    (hi : i ≤ G.k) (hx : x ∈ G.centers i)
    (hf : G.tag t i x = .full) (hsub : G.baseSet i x ⊆ F G t)
    (hw : Layout.margin b i ≤ w) :
    massSums G U w t X (G.baseSet i x) := by
  have he := factor_ne_zero G hX hi hx
  rw [hf] at he
  have hv := full_angle_window G (U := U) (c₅ := c) (i := i)
    (v := u G U X i x) hb he
  have hl : 1-w ≤ u G U X i x :=
    (sub_le_sub_left hw 1).trans hv.1
  have hr : u G U X i x ≤ 2+w :=
    hv.2.trans (add_le_add le_rfl hw)
  unfold massSums
  constructor <;> rw [density_subdivision G hu hi x]
  · refine Finset.sum_le_sum fun z hz => ?_
    rw [ite_eq_left (hsub hz)]
    exact hl
  · refine Finset.sum_le_sum fun z hz => ?_
    rw [ite_eq_left (hsub hz)]
    exact le_add_of_le_of_nonneg hr
      (ite_nonneg (add_nonneg zero_le_one (base_u_nonnegative G hu X z)) le_rfl)

/-- At a fixed margin the estimates pass from all children to the parent. -/
private lemma mass_sums_children {w : ℝ}
    (hi : i+1 ≤ G.k) (hx : x ∈ G.centers (i+1))
    (h : ∀ y ∈ G.centers i, y ∈ cube (G.sideAt (i+1)) x →
      massSums G U w t X (G.baseSet i y)) :
    massSums G U w t X (G.baseSet (i+1) x) := by
  have hchild (y : V d L) (hy : y ∈ G.centers i ∩ cube (G.sideAt (i+1)) x) :=
    h y (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2
  unfold massSums
  constructor <;> rw [decompose_children G _ hi hx,decompose_children G _ hi hx]
  · exact Finset.sum_le_sum fun y hy => (hchild y hy).1
  · exact Finset.sum_le_sum fun y hy => (hchild y hy).2

/-- Every read block admits the additive estimates at any margin
at least as large as the margin of its level. -/
private lemma read_mass_sums (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0) {w : ℝ}
    {j : ℕ} (hj : j ≤ G.k) (hw : Layout.margin b j ≤ w)
    {a : V d L} (ha : a ∈ G.centers j) (hr : G.tag t j a ≠ .none) :
    massSums G U w t X (G.baseSet j a) := by
  induction j generalizing a with
  | zero =>
    by_cases hf : a ∈ F G t
    · have hsub : G.baseSet 0 a ⊆ F G t := by
        rw [base_zero]
        exact Finset.singleton_subset_iff.mpr hf
      have hfull := all_full G hu hb ht hX hj ha hr hsub
      exact full_mass_sums G hu hb hX hj ha hfull hsub hw
    · simp only [massSums,base_zero,Finset.sum_singleton,hf,ite_false]
      refine ⟨base_u_nonnegative G hu X a,?_⟩
      by_cases hm : a ∈ mixed G t
      · rw [ite_eq_left hm]
        exact le_add_of_nonneg_of_le (by norm_num)
          (le_add_of_nonneg_left zero_le_one)
      rw [ite_eq_right hm,add_zero]
      have hfew : a ∈ few G t :=
        Finset.mem_union.mpr (((in_some_class G t ha).resolve_left hf).resolve_left hm)
      exact (few_density_le G hb.1 hX hfew).trans (by linarith only [hb.2])
  | succ j ih =>
    by_cases he : G.expanded t (j+1) a
    · have hw' : Layout.margin b j ≤ w := by
        linarith only [margin_inc hb.1 j,margin_room hb.1 (j+1),
          (mid_bound hb (j+1)).2.1,hw]
      refine mass_sums_children G hj ha ?_
      intro y hy hy'
      exact ih (Nat.le_of_succ_le hj) hw' hy (children_read G ht hj ha he y hy hy')
    · obtain ⟨hf,hsub⟩ := internal_full G ht hj ha hr he
      exact full_mass_sums G hu hb hX hj ha hf hsub hw

/-- Evaluate the two site sums and retain the remaining nonnegative
components of the local payment. -/
private lemma boundedMass_of_sums (hu : 0 < U) {w : ℝ} (hi : i ≤ G.k)
    (h : massSums G U w t X (G.baseSet i x)) :
    boundedMass G U w t X i x := by
  have hdiff : (G.baseSet i x).filter (fun z => z ∉ F G t) =
      G.baseSet i x \ F G t := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_sdiff]
  have hp : (∑ z ∈ G.baseSet i x ∩ mixed G t, (1 + u G U X 0 z)) ≤
      pay G U t X (G.baseSet i x) := by
    unfold Labels.pay
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_
    · exact Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => ind_nonnegative _
    · exact div_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (unit_volume_pos G hu 0).le _)
  unfold massSums at h
  obtain ⟨hl,hr⟩ := h
  rw [density_subdivision G hu hi x,Finset.sum_ite_mem] at hl
  rw [density_subdivision G hu hi x,Finset.sum_add_distrib,Finset.sum_ite,
    Finset.filter_mem_eq_inter,hdiff,Finset.sum_ite_mem] at hr
  have hquarter (v : ℝ) : v * (1/4) = v/4 := by
    rw [← mul_div_assoc,mul_one]
  simp only [Finset.sum_const,nsmul_eq_mul,hquarter] at hl hr
  dsimp only [boundedMass,fullCells,sparseCells]
  exact ⟨hl,hr.trans (add_le_add le_rfl hp)⟩

theorem opened_mass (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i+1 ≤ G.k) (hx : x ∈ G.centers (i+1)) (ho : G.expanded t (i+1) x) :
    boundedMass G U (Layout.margin b i) t X (i+1) x := by
  refine boundedMass_of_sums G hu hi (mass_sums_children G hi hx ?_)
  intro y hy hy'
  exact read_mass_sums G hu hb ht hX (Nat.le_of_succ_le hi) le_rfl hy
    (children_read G ht hi hx ho y hy hy')

end FromZero.Contours
