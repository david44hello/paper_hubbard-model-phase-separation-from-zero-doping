-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ErrorBudget
public import FromZero.Compatible
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U C ν ε η r δ b w c₅ : ℝ} {ψ : Vec d L} {h k : ℕ} {Z : Potential d L} {Y : RotationAt d L}

/-- The tolerances are independent of the interaction strength. -/
structure TestBand (ν ε b β : ℝ) : Prop where
  positive : 0 < β
  low : 4*β ≤ ε
  high : 1-ν < (1-2*b)-3*β
  gap : 4*β ≤ (1-2*b)-3*β
  small : β ≤ 3

lemma test_band_exists (hν : 0 < ν) (hε : 0 < ε) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hbν : 8*b ≤ ν) : ∃ β, TestBand ν ε b β := by
  obtain ⟨β,hβ,ht⟩ := exists_between
    (lt_min (lt_min (show 0 < ε/4 by positivity) (show 0 < ν/8 by positivity))
      (by norm_num : (0:ℝ) < 1/16))
  rw [lt_min_iff,lt_min_iff] at ht
  exact ⟨β,hβ,by linarith [ht.1.1],by linarith [ht.1.2],
    by linarith [hb.2,ht.2],by linarith [ht.2]⟩

variable {β : ℝ}

lemma grid_deviations (hg : Prescribed G) (hu : 0 < U)
    (hy : Realization (d := d) Y Z U C k)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : TestBand ν ε b β)
    (hw : 1 ≤ G.scale U 0) (hw' : G.scale U 0 ≤ w)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hδ : 0 < δ)
    (hp : thinConstant d w * G.scale U G.k ^ d.toNat * leafMean G U b c₅ (Y ψ) ≤
       δ * volume d U L) :
    let a := topSize G U
    let r := β*a
    let e := gridError G Y ψ U C r
    r * gridSum G ψ (bad ν ε a) ≤ δ * volume d U L + 3*(r*e) ∧
    r * (h/(3*a) - gridSum G ψ (rich ν a)) ≤ δ * volume d U L + r*e := by
  have ha : 0 < topSize G U :=
    mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu _) _)
  have hr := mul_pos ht.positive ha
  have h₁ : 4*(β * topSize G U) ≤ ε * topSize G U := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.low ha.le
  have h₂ : (1-ν)*topSize G U < richSize G U b - 3*(β * topSize G U) := by
    simpa only [sub_mul,mul_assoc,richSize,topSize,one_mul] using mul_lt_mul_of_pos_right ht.high ha
  have h₃ : 4*(β * topSize G U) ≤ richSize G U b - 3*(β * topSize G U) := by
    simpa only [sub_mul,mul_assoc,richSize,topSize,one_mul] using mul_le_mul_of_nonneg_right ht.gap ha.le
  obtain ⟨hbad,hR⟩ := grid_probabilities G (c₅ := c₅) hy hg hu hb hw hw' hh hψ hn hr h₁ h₂ h₃
  have hb' := mul_le_mul_of_nonneg_left hbad hr.le
  rw [mul_add,mul_div_cancel₀ _ hr.ne'] at hb'
  have hq := div_le_div_of_nonneg_right hp (show 0 ≤ 3*topSize G U by positivity)
  have hlow : β * topSize G U ≤ 3*topSize G U :=
    mul_le_mul_of_nonneg_right ht.small ha.le
  have hq' := hq.trans (div_le_div_of_nonneg_left (mul_pos hδ (volume_pos d L hu)).le hr hlow)
  have hR' := mul_le_mul_of_nonneg_left
    (hR.trans (add_le_add (add_le_add le_rfl hq') le_rfl)) hr.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ hr.ne'] at hR'
  constructor
  · linarith only [hb',hp]
  · linarith only [hR']

def shiftGrid (g : V d L → Occupation d L → ℝ) (ψ : Vec d L) (P : ℝ → Prop) :=
  ∑ t : V d L, gridSum G (shifted (d := d) g t ψ) P

theorem shift_grid_bounds (hg : Prescribed G) (hu : 0 < U)
    (hy : Realization (d := d) Y Z U C k)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : TestBand ν ε b β)
    (hw : 1 ≤ G.scale U 0) (hw' : G.scale U 0 ≤ w)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hδ : 0 < δ) {g : V d L → Occupation d L → ℝ}
    (hs : ∀ t, Spin.shiftSigns (d := d) (4 • t) (g t))
    (hp : ∀ t, thinConstant d w * G.scale U G.k ^ d.toNat *
        leafMean G U b c₅ (Y (shifted (d := d) g t ψ)) ≤ δ * volume d U L)
    (he : meanError G Y ψ U C (β*topSize G U) g ≤
      5 * δ * torusSites d L * volume d U L) :
    let a := topSize G U
    let r := β*a
    let N := (torusSites d L:ℝ)
    r * shiftGrid G g ψ (bad ν ε a) ≤ 16*δ*N*volume d U L ∧
    r * (N * (h/(3*a)) - shiftGrid G g ψ (rich ν a)) ≤ 16*δ*N*volume d U L := by
  have hv (t : V d L) := uniform_cost_translate (hs t) hy hψ
  have hc (t : V d L) := grid_deviations G hg hu hy hb ht hw hw' hh (hv t).1
    ((hv t).2.1.trans hn) hδ (hp t)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun t _ => (hc t).1
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun t _ => (hc t).2
  have hN : Fintype.card (V d L) = torusSites d L := card_site _ _
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,hN,← Finset.mul_sum] at h₁
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,hN] at h₂
  unfold meanError shifted at he
  dsimp only [shiftGrid,shifted]
  have hpos := mul_pos (mul_pos hδ (torusSites_pos_real d (L := L))) (volume_pos d L hu)
  constructor
  · linarith only [h₁,he]
  · linarith only [h₂,he,hpos]

end FromZero
