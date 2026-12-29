-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Boundary
public import FromZero.ChargeSplit
public import FromZero.Small
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U S b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

lemma full_interior (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) (hs : s ∈ leaves G) :
    ∑ z ∈ F G s, n G X 0 z ≤
      3*rhoStarConst d * interiorVolume G U s +
      3*rhoStarConst d * G.scale U 0 ^ d.toNat * ((2*G.M+1:ℕ):ℝ)^d.toNat * P G U s X := by
  have he : ((F G s).card:ℝ) ≤
      ((F G s \ thick G (N G s) G.M).card:ℝ) +
      ((2*G.M+1:ℕ):ℝ)^d.toNat * P G U s X := by
    have hsum := Finset.card_sdiff_add_card_inter (F G s) (thick G (N G s) G.M)
    exact (show ((F G s).card:ℝ) =
      ((F G s \ thick G (N G s) G.M).card:ℝ) + ((F G s ∩ thick G (N G s) G.M).card:ℝ)
      by exact_mod_cast hsum.symm).le.trans (add_le_add le_rfl (boundary_volume G hu s X G.M))
  refine (full_bound G hu hb hx hs).trans ?_
  have hv := unit_volume_pos G hu 0
  have hr := Sec1.rhoStarConst_pos d
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤
    3 * (rhoStarConst d * G.scale U 0 ^ d.toNat))).trans_eq ?_
  unfold interiorVolume
  ring

def countConstant (d : Dim) (S : ℝ) (M : ℕ) :=
  24 * rhoStarConst d +
  8 * (3*rhoStarConst d * S^d.toNat * ((2*M+1:ℕ):ℝ)^d.toNat +
      rhoStarConst d * S^d.toNat + rhoStarConst d * (S^d.toNat)^2) +
  2*S^(d.toNat+2)

lemma countConstant_pos (d : Dim) {s : ℝ} (hs : 0 < s) (M : ℕ) :
    0 < countConstant d s M := by
  have h := Sec1.rhoStarConst_pos d
  unfold countConstant
  positivity

lemma countConstant_mono (d : Dim) {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (M : ℕ) :
    countConstant d s M ≤ countConstant d t M := by
  have hr := Sec1.rhoStarConst_pos d
  have ht := hs.trans_le h
  unfold countConstant
  gcongr

theorem leaf_count (hu : 1 ≤ U) (hr : 1 ≤ polaronR d U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hscale : 1 ≤ G.scale U 0) (hx : amp G U b c₅ s X ≠ 0) (hs : s ∈ leaves G)
    {h : ℕ} (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h) :
    (h:ℝ) ≤ countConstant d (G.scale U 0) G.M * (interiorVolume G U s + penalty G U b c₅ s X) := by
  have hp := zero_lt_one.trans_le hu
  have hρ := Sec1.rhoStarConst_pos d
  have ht := unit_volume_pos G hp 0
  let T := interiorVolume G U s + penalty G U b c₅ s X
  have hv := volume_nonnegative G hp s
  have hP : 0 ≤ P G U s X := pay_nonnegative G hp s X _
  have hJ := J_nonnegative G hp b c₅ s X
  have hcost := cost_lower (G := G) hu hr hscale (b := b) (c₅ := c₅) s X
  have h₁ : interiorVolume G U s ≤ T := by unfold T; linarith
  have h₂ : P G U s X ≤ T := by unfold T; linarith
  have h₃ : Jcost G U b c₅ s X ≤ T := by unfold T; linarith
  refine (split_total G hp hx hh hX).trans ?_
  have hf := full_interior G hp hb hx hs
  have hm := mixed_bound G hp s X
  have ho := occupied_bound G hp hb hx
  change _ ≤ countConstant d (G.scale U 0) G.M * T
  have hfull := hf.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have hmix := hm.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hocc := ho.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hvoid := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2 * G.scale U 0 ^ (d.toNat+2)
    by positivity)
  unfold countConstant
  linarith only [hfull,hmix,hocc,hvoid]

/-- The counting estimate is uniform in the number of levels. Only the
base width and the fixed number of boundary layers enter its constant. -/
theorem charge_law (d : Dim) : ChargeLaw d := by
  intro b hb M _ c₅ _
  filter_upwards [eventually_ge_atTop (1:ℝ)] with S hS
  refine ⟨countConstant d (S+1) M,countConstant_pos d (by linarith) M,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),radius_large d] with U hu hr
  intro L inst G hG h hh s hs X hX hx
  have hp := zero_lt_one.trans_le hu
  have hc := leaf_count G hu hr hb hG.1.2.2.2.1 hx hs hh hX
  have ht := countConstant_mono d (unit_volume_pos G hp 0) hG.2.2.2.2 G.M
  rw [hG.2.1] at ht hc
  have hcost := cost_lower (G := G) hu hr hG.1.2.2.2.1 (b := b) (c₅ := c₅) s X
  have hv := volume_nonnegative G hp s
  have hP : 0 ≤ P G U s X := pay_nonnegative G hp s X _
  have hJ := J_nonnegative G hp b c₅ s X
  exact hc.trans (mul_le_mul_of_nonneg_right ht (by linarith only [hv,hP,hJ,hcost]))

theorem energy_from_labels (hc : lemma_2_1) (hl : proposition_6_1) (hm : ∀ d, MassLaw d) :
    theorem_7_1 ∧ theorem_1_1 ∧ corollary_1_2 :=
  energy_conclusions hc hl hm charge_law

end FromZero
