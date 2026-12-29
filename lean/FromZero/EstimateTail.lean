-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Support
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

lemma unit_volume_pos (hu : 0 < U) (i : ℕ) : 0 < G.scale U i :=
  div_pos (Nat.cast_pos.mpr (Nat.mul_pos (G.positive _) G.grid.positive))
    (HubbardSurface.polaronR_pos d hu)

theorem occupied_n (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : amp G U b c₅ s X ≠ 0) {a : V d L} (ha : a ∈ occupied G s) :
    n G X 0 a ≤ rhoStarConst d * G.scale U 0 ^ d.toNat := by
  obtain ⟨hc,hm⟩ := (in_cells G (s := s) (· = .low) a).mp ha
  have he := factor_ne_zero G hs (Nat.zero_le _) hc
  change G.tag s 0 a = .low at hm
  have hp := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) d.toNat)
  by_contra! hh
  have ht : 1 < u G U X 0 a := (one_lt_div hp).mpr hh
  have hlarge : 1 ≤ 8 * u G U X 0 a / b - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hb.1]
    linarith [hb.2]
  have hsat : ramp (8 * u G U X 0 a / b - 1) = Real.pi/2 := by
    rw [ramp,min_eq_left (hlarge.trans (le_max_right _ _)),mul_one]
  simp [factor,hm,hsat] at he

lemma price_components (hu : 0 < U) (s : G.Record) (X : Occupation d L) :
    (∑ a ∈ mixed G s, (1 + u G U X 0 a)) ≤ P G U s X ∧
    ((occupied G s).card : ℝ) / G.scale U 0 ^ d.toNat ≤ P G U s X := by
  have hp := unit_volume_pos G hu 0
  have hr := Sec1.rhoStarConst_pos d
  have hm : mixed G s ⊆ G.centers 0 := fun x hx =>
    ((in_cells G (s := s) (fun m => m = .thin ∨ m = .high) x).mp hx).1
  have ho : occupied G s ⊆ G.centers 0 := fun x hx =>
    ((in_cells G (s := s) (· = .low) x).mp hx).1
  have hnn : 0 ≤ ∑ a ∈ mixed G s, (1 + u G U X 0 a) :=
    Finset.sum_nonneg fun x _ => add_nonneg zero_le_one
      (div_nonneg (n_nonnegative G X 0 x) (by positivity))
  have hc : 0 ≤ ∑ x ∈ G.centers 0 ∩ F G s, ∑ y ∈ G.centers 0 ∩ few G s,
      ind (torusMaxDist x y ≤ G.q) := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    unfold ind
    split <;> simp
  have hocc : 0 ≤ ((occupied G s).card : ℝ) / G.scale U 0 ^ d.toNat := by positivity
  rw [P,pay,Finset.inter_eq_right.mpr hm, Finset.inter_eq_right.mpr ho]
  constructor <;> linarith only [hnn,hc,hocc]

theorem mixed_bound (hu : 0 < U) (s : G.Record) (X : Occupation d L) :
    ∑ a ∈ mixed G s, n G X 0 a ≤ rhoStarConst d * G.scale U 0 ^ d.toNat * P G U s X := by
  have hp := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) d.toNat)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_components G hu s X).1 hp.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [u,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  exact le_add_of_nonneg_left hp.le

theorem occupied_bound (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : amp G U b c₅ s X ≠ 0) :
    ∑ a ∈ occupied G s, n G X 0 a ≤
      rhoStarConst d * (G.scale U 0 ^ d.toNat)^2 * P G U s X := by
  have hp := unit_volume_pos G hu 0
  have hr := Sec1.rhoStarConst_pos d
  refine (Finset.sum_le_sum (s := occupied G s) fun x hx => occupied_n G hu hb hs hx).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_components G hu s X).2
    (by positivity : 0 ≤ rhoStarConst d * (G.scale U 0 ^ d.toNat)^2))
  exact le_of_eq (by field_simp)

end FromZero
