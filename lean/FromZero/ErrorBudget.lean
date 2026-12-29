-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SharpError
public import FromZero.DoublonBound
public import FromZero.TiltedFloor
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U C r θ δ K : ℝ} {ψ : Vec d L} {h k : ℕ} {Z : Potential d L} {Y : RotationAt d L}

def rotationTotal (U C : ℝ) := ∑ a ∈ G.centers G.k, rotationError G U C a

lemma rotation_total_le (hg : Prescribed G) (hu : 0 < U) (hC : 0 ≤ C)
    (hr : 1 ≤ polaronR d U) :
    2 * rotationTotal G U C ≤ 1536 * C / G.scale U G.k * volume d U L := by
  have hq := Nat.cast_pos (α := ℝ) |>.mpr G.grid.positive
  have hB := Nat.cast_pos (α := ℝ) |>.mpr (side_pos G G.k)
  have hR := HubbardSurface.polaronR_pos d hu
  have he (a) (ha : a ∈ G.centers G.k) :
      rotationError G U C a ≤ 768 * C / U * (G.sideAt G.k:ℝ)^(d.toNat-1) := by
    refine (mul_le_mul_of_nonneg_left (card_variationSet_top_real G hg ha)
      (show 0 ≤ C / U * (16 / (G.q:ℝ)) by positivity)).trans_eq ?_
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hN : 0 < (torusSites d L:ℝ) := torusSites_pos_real d
  have hℓ := unit_volume_pos G hu G.k
  have hk : G.scale U G.k ≤ (G.sideAt G.k:ℝ) := div_le_self (Nat.cast_nonneg _) hr
  refine le_trans ?_ (mul_le_mul
    (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 1536*C) hℓ hk)
    (sites_by_U hu hr L) (by positivity) (by positivity))
  rw [← lattice_volume G,show (G.sideAt G.k:ℝ)^d.toNat =
    (G.sideAt G.k:ℝ)^(d.toNat-1) * (G.sideAt G.k:ℝ) by
      rw [← pow_succ,Nat.sub_add_cancel (by have := WeakExchange.dim_two_le d; omega)]]
  exact le_of_eq (by field_simp; ring)

lemma grid_error_eq (Y : RotationAt d L) (ψ : Vec d L) (U C : ℝ) (hr : 0 < r) :
    r * gridError G Y ψ U C r =
      hardError G ψ + 2 * rotationTotal G U C + rotatedError G (Y ψ) := by
  unfold gridError loss hardError rotationTotal rotatedError
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_add,mul_add,mul_left_comm r (2:ℝ),mul_div_cancel₀ _ hr.ne',
    mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']

def shifted (g : V d L → Occupation d L → ℝ) (t : V d L) (ψ : Vec d L) :=
  Spin.pull (Spin.shiftO (d := d) (4 • t)) (g t) ψ

def meanError (Y : RotationAt d L) (ψ : Vec d L) (U C r : ℝ)
    (g : V d L → Occupation d L → ℝ) :=
  ∑ t : V d L, r * gridError G Y (shifted (d := d) g t ψ) U C r

theorem grid_error_average (hg : Prescribed G) (hr : 0 < r) (hθ : 0 ≤ θ)
    (hy : Realization (d := d) Y Z U C k) (hh : h ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    {g : V d L → Occupation d L → ℝ} (hs : ∀ t, Spin.shiftSigns (d := d) (4 • t) (g t)) :
    meanError G Y ψ U C r g ≤
      edgeCap d * G.q / G.sideAt G.k * (torusSites d L:ℝ) * (h + 2 * expect (D d L) ψ) +
      (torusSites d L:ℝ) * (2 * rotationTotal G U C) +
      (motionCap d * θ * torusSites d L * expect (D d L) (Y ψ) +
        2 * torusSites d L * farMean d (θ * G.sideAt G.k) (Y ψ)) := by
  have hshift (t : V d L) :
      Y (shifted (d := d) g t ψ) = shifted (d := d) g t (Y ψ) :=
    hy.2.2.2.1 (4 • t) ⟨t,rfl⟩ (g t) (hs t) ψ
  have he : Fintype.card (V d L) = torusSites d L := Phys.card_site _ _
  have hm : Y ψ ∈ sectorH d L h := (hy.2.2.1 _ _).mpr hψ
  unfold meanError
  simp_rw [grid_error_eq G _ _ _ _ hr,hshift]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,he]
  exact add_le_add (add_le_add (translated_hard_error G hg hh hψ hn hs) le_rfl)
    (translated_mark_error G hg hθ hh hm hs)

lemma ratio_sides (hu : 0 < U) :
    edgeCap d * G.q / G.sideAt G.k = edgeCap d * G.scale U 0 / G.scale U G.k := by
  have hp := HubbardSurface.polaronR_pos d hu
  have hq := Nat.cast_pos (α := ℝ) |>.mpr (side_pos G G.k)
  rw [Layout.scale,Layout.scale,show G.sideAt 0 = G.q by simp [Layout.sideAt,G.base]]
  field_simp

theorem average_budget (hg : Prescribed G) (hu : 0 < U) (hr : 0 < r)
    (hR : 1 ≤ polaronR d U) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hy : Realization (d := d) Y Z U C k) (hh : h ≤ torusSites d L)
    (hh' : (h:ℝ) ≤ rhoStarConst d * volume d U L)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hD : expect (D d L) ψ ≤ K*volume d U L) (hDY : expect (D d L) (Y ψ) ≤ K*volume d U L)
    (ha : edgeCap d * G.scale U 0 / G.scale U G.k * (rhoStarConst d + 2*K) ≤ δ)
    (hb : 1536 * C / G.scale U G.k ≤ δ)
    (hc : motionCap d * θ * K ≤ δ)
    (hf : farMean d (θ * G.sideAt G.k) (Y ψ) ≤ δ * volume d U L)
    {g : V d L → Occupation d L → ℝ} (hs : ∀ t, Spin.shiftSigns (d := d) (4 • t) (g t)) :
    meanError G Y ψ U C r g ≤ 5 * δ * torusSites d L * volume d U L := by
  have hN := torusSites_pos_real d (L := L)
  have hV := volume_pos d L hu
  have hq := unit_volume_pos G hu 0
  have hB := unit_volume_pos G hu G.k
  have hm := motionCap_pos d
  have he : 0 < edgeCap d := by unfold edgeCap; positivity
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hh' (mul_le_mul_of_nonneg_left hD
    (by norm_num : (0:ℝ) ≤ 2))) (show 0 ≤ edgeCap d * G.scale U 0 / G.scale U G.k *
      torusSites d L by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ((rotation_total_le G hg hu hC hR).trans
    (mul_le_mul_of_nonneg_right hb hV.le)) hN.le
  have h₃ := mul_le_mul_of_nonneg_left hDY
    (show 0 ≤ motionCap d * θ * torusSites d L by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * (torusSites d L:ℝ) by positivity)
  have hv := mul_pos hN hV
  refine (grid_error_average G hg hr hθ hy hh hψ hn hs).trans ?_
  rw [ratio_sides G hu]
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right ha hv.le,
    mul_le_mul_of_nonneg_right hc hv.le]

end FromZero
