-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Full
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

lemma margin_inc (hb : 0 < b) (i : ℕ) :
    Layout.margin b i ≤ Layout.mid b (i+1) := by
  have h : 0 ≤ (1/2:ℝ)^i * b := by positivity
  simp only [Layout.mid,Layout.prior,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    Layout.margin,pow_succ]
  linarith only [h]

lemma margin_room (hb : 0 < b) (i : ℕ) :
    Layout.mid b i + Layout.gap b i / 6 ≤ Layout.margin b i := by
  cases i with
  | zero =>
    norm_num [Layout.mid,Layout.prior,Layout.margin,Layout.gap]
    linarith
  | succ j =>
    have h : 0 ≤ (1/2:ℝ)^j * b := by positivity
    simp only [Layout.mid,Layout.prior,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      Layout.margin,Layout.gap,pow_succ]
    linarith only [h]

lemma full_angle_window {i : ℕ} {v : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (he : Real.cos (G.angle U b c₅ i false v) ≠ 0) :
    v ∈ Set.Icc (1 - Layout.margin b i) (2 + Layout.margin b i) := by
  have hg := (mid_bound hb i).2.1
  let r := max (1 - Layout.mid b i - v) (v - 2 - Layout.mid b i)
  have hr : r < Layout.gap b i / 6 := by
    by_contra! h
    have hs : 0 ≤ G.steep U b c₅ i := Real.sqrt_nonneg _
    have hx : -G.steep U b c₅ i * Layout.gap b i / 12 +
        G.steep U b c₅ i * (r - Layout.gap b i / 12) ≥ 0 := by
      linarith only [mul_nonneg hs (sub_nonneg.mpr h)]
    have hangle : G.angle U b c₅ i false v = Real.pi / 2 := by
      change (if r ≤ Layout.gap b i / 12 then _ else _) = _
      rw [ite_eq_right (by linarith : ¬r ≤ Layout.gap b i / 12)]
      apply min_eq_left
      rw [Layout.noise,mul_assoc,← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hx)
    exact he (by rw [hangle,Real.cos_pi_div_two])
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  constructor <;> linarith only [h₁,h₂,margin_room hb.1 i]

lemma no_angle {i : ℕ} {v : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (he : v ∈ Set.Icc (1 - Layout.margin b i) (2 + Layout.margin b i)) :
    G.angle U b c₅ (i+1) false v = 0 := by
  have hg := (mid_bound hb (i+1)).2.1
  let r := max (1 - Layout.mid b (i+1) - v) (v - 2 - Layout.mid b (i+1))
  have h : r ≤ 0 := max_le (by linarith [margin_inc hb.1 i,he.1])
    (by linarith [margin_inc hb.1 i,he.2])
  change (if r ≤ Layout.gap b (i+1) / 12 then _ else _) = _
  rw [ite_eq_left (show r ≤ Layout.gap b (i+1) / 12 by linarith)]
  change G.noise U b c₅ (i+1) * (max 0 r / (Layout.gap b (i+1) / 12)) = 0
  rw [max_eq_left h,zero_div,mul_zero]

lemma base_mass (hu : 0 < U) {i : ℕ} (hi : i ≤ G.k) (a : V d L) :
    n G X i a = ∑ _ ∈ G.baseSet i a,
      (rhoStarConst d * G.scale U 0 ^ d.toNat * u G U X i a) := by
  rw [Finset.sum_const,nsmul_eq_mul,block_size G hi,Nat.cast_pow,← mul_assoc,u]
  have he : G.scale U i = (G.mult i:ℝ)*G.scale U 0 := by
    simp [Layout.scale,Layout.sideAt,G.base,mul_div_assoc]
  have hp : 0 < G.scale U i := div_pos (Nat.cast_pos.mpr (side_pos G i))
    (HubbardSurface.polaronR_pos d hu)
  have h := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos hp d.toNat)
  rw [show (G.mult i : ℝ)^d.toNat * (rhoStarConst d * G.scale U 0 ^ d.toNat) =
    rhoStarConst d * G.scale U i ^ d.toNat from by rw [he,mul_pow,mul_left_comm]]
  rw [mul_div_cancel₀ _ h.ne']

lemma all_full {i : ℕ} (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : s ∈ leaves G) (hx : amp G U b c₅ s X ≠ 0) (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) (ht : G.tag s i a ≠ .none)
    (hf : G.baseSet i a ⊆ F G s) : G.tag s i a = .full := by
  induction i generalizing a with
  | zero =>
    have h := (tag_legal G hs ht).2.2
    rcases h with h|h
    · exact h
    have hm : a ∈ N G s := (in_cells G (s := s) fine _).mpr ⟨ha,by simpa using h⟩
    exact ((Finset.mem_sdiff.mp (hf (by simp [base_zero]))).2 hm).elim
  | succ i ih =>
    by_cases he : G.expanded s (i+1) a
    · have hi' : i ≤ G.k := by omega
      let A := G.centers i ∩ cube (G.sideAt (i+1)) a
      let V₀ := rhoStarConst d * G.scale U 0 ^ d.toNat
      have child (y : V d L) (hy : y ∈ A) :
          u G U X i y ∈ Set.Icc (1 - Layout.margin b i) (2 + Layout.margin b i) := by
        obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
        have hsub : G.baseSet i y ⊆ G.baseSet (i+1) a := by
          rw [block_membership G hi' hy,block_membership G hi ha]
          intro z hz
          obtain ⟨hc,hz⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨hc,?_⟩
          exact (cube_subset_cube_iff (side_dvd G (Nat.le_succ i)) (level_dvd G hi) ha hy).mpr hy' hz
        have htag := ih hi' hy (children_read G hs hi ha he y hy hy') (hsub.trans hf)
        have hv := factor_ne_zero G hx hi' hy
        rw [htag] at hv
        exact full_angle_window G (U := U) (c₅ := c₅) hb hv
      have hp : 0 < V₀ := mul_pos (Sec1.rhoStarConst_pos d)
        (pow_pos (div_pos (Nat.cast_pos.mpr (side_pos G 0)) (HubbardSurface.polaronR_pos d hu)) _)
      have hv : 0 < ((G.baseSet (i+1) a).card:ℝ) := by
        rw [block_size G hi]
        exact_mod_cast pow_pos (G.positive _) _
      have hsum : (∑ y ∈ A, n G X i y) = n G X (i+1) a := by
        rw [n_subdivision G (i+1) a,decompose_children G _ hi ha]
        exact Finset.sum_congr rfl fun y _ => n_subdivision G i y
      have sum_const (r : ℝ) : (∑ y ∈ A, ∑ _ ∈ G.baseSet i y, V₀ * r) =
          ((G.baseSet (i+1) a).card:ℝ) * (V₀*r) := by
        rw [← decompose_children G (fun _ => V₀*r) hi ha,Finset.sum_const,nsmul_eq_mul]
      have window : u G U X (i+1) a ∈ Set.Icc (1 - Layout.margin b i) (2 + Layout.margin b i) := by
        have heq : ((G.baseSet (i+1) a).card:ℝ) * (V₀ * u G U X (i+1) a) =
            ∑ y ∈ A, n G X i y := by
          rw [hsum,base_mass G hu hi a,Finset.sum_const,nsmul_eq_mul]
        constructor
        · apply le_of_mul_le_mul_left _ hp
          apply le_of_mul_le_mul_left _ hv
          rw [heq,← sum_const]
          refine Finset.sum_le_sum fun y hy => ?_
          rw [base_mass G hu hi' y]
          exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (child _ hy).1 hp.le
        · apply le_of_mul_le_mul_left _ hp
          apply le_of_mul_le_mul_left _ hv
          rw [heq,← sum_const]
          refine Finset.sum_le_sum fun y hy => ?_
          rw [base_mass G hu hi' y]
          exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (child _ hy).2 hp.le
      rcases (tag_legal G hs ht).2.2 with h|h
      · exact h
      have hne : G.tag s (i+1) a = .neither := by simpa using h
      have hv' := factor_ne_zero G hx hi ha
      simp [factor,hne,no_angle G (U := U) (c₅ := c₅) hb window] at hv'
    · exact (internal_full G hs hi ha ht he).1

end FromZero
