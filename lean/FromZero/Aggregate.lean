-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Positivity
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
  {U ε b c₄ c₅ m c c₆ C a η B : ℝ}

def MassAt (G : Layout d L) (U b c₅ : ℝ) :=
  ∀ X : Occupation d L, ∑ s ∈ leaves G, (amp G U b c₅ s X)^2 = 1

def CountAt (G : Layout d L) (U b c₅ B : ℝ) :=
  ∀ h ≤ torusSites d L, ∀ s ∈ leaves G, ∀ X : Occupation d L,
    X.card = torusSites d L - h → amp G U b c₅ s X ≠ 0 →
      (h:ℝ) ≤ B * (interiorVolume G U s + penalty G U b c₅ s X)

lemma sum_norms (hm : MassAt G U b c₅) (ψ : Vec d L) :
    ∑ s ∈ leaves G, ‖branch G U b c₅ s ψ‖^2 = ‖ψ‖^2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← one_mul (‖ψ X‖^2),← hm X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  change ‖(amp G U b c₅ s X : ℂ) * ψ X‖^2 = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

lemma count_on_leaf (hc : CountAt G U b c₅ B)
    {h : ℕ} (hh : h ≤ torusSites d L) {s : G.Record} (hs : s ∈ leaves G)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (hsup : Supported G U b c₅ s ψ) :
    h * ‖ψ‖^2 ≤ B * (interiorVolume G U s * ‖ψ‖^2 + avg (d := d) ψ (penalty G U b c₅ s)) := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, avg,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X _
  by_cases he : ψ X = 0
  · simp [he]
  have hn : X.card = torusSites d L - h := Classical.byContradiction fun hbad => he (hψ X hbad)
  have ha : amp G U b c₅ s X ≠ 0 := fun hz => he (hsup X hz)
  linarith only [mul_le_mul_of_nonneg_right (hc h hh s hs X hn ha) (sq_nonneg ‖ψ X‖)]

def unitPrice (d : Dim) (b c : ℝ) := c * b ^ ((d.toReal-1)/d.toReal)

/-- Subtract the two localization costs after reserving the same amount
for the sum over leaves. -/
lemma after_cost (hu : 0 < U)
    (hc : 2*c₄ ≤ unitPrice d b c) (hj : 2*c₄ ≤ c₆)
    (hl : LeafBound G Z U b c₅ m c c₆ C a η)
    {h : ℕ} (hh : h ≤ torusSites d L) {s : G.Record} (hs : s ∈ leaves G)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (hsup : Supported G U b c₅ s ψ) :
    c₄ * avg (d := d) ψ (penalty G U b c₅ s) +
      gapCost d U b m / 2 * interiorVolume G U s * ‖ψ‖^2 -
      (C*a*h + η * volume d U L) * ‖ψ‖^2 ≤
    grandCost Z U h ψ - c₄ * avg (d := d) ψ (penalty G U b c₅ s) := by
  have he := homogeneous_leaf hl hh hs hψ hsup
  have hscale : 0 ≤ G.scale U 0 := div_nonneg (Nat.cast_nonneg _)
    (HubbardSurface.polaronR_pos d hu).le
  have hp : 0 ≤ avg (d := d) ψ (fun X => P G U s X) :=
    avg_nonnegative ψ fun X => pay_nonnegative G hu _ _ _
  have hj' : 0 ≤ avg (d := d) ψ (Jcost G U b c₅ s) :=
    avg_nonnegative ψ (J_nonnegative G hu b c₅ s)
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg
    (pow_nonneg hscale (d.toNat-1)) hp)
  have h₂ := mul_le_mul_of_nonneg_right hj (mul_nonneg
    (mul_nonneg (sq_nonneg (polaronR d U)) hu.le) hj')
  rw [avg_penalty]
  unfold interface at he
  unfold unitPrice at h₁
  linarith only [he,h₁,h₂]

lemma split_charge {h t P V g : ℝ} (hh : h ≤ B*(V+P)) (hb : 0 < B)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hp : 0 ≤ P) (hv : 0 ≤ V) (hg : 0 ≤ g) :
    t / B * min g 1 * h ≤ t * P + g/2 * V := by
  have hm : 0 ≤ min g 1 := le_min hg zero_le_one
  have hl := mul_le_mul_of_nonneg_left hh (mul_nonneg (div_pos ht hb).le hm)
  have hcancel : t/B * min g 1 * (B*(V+P)) = t * min g 1 * (V+P) := by field_simp
  rw [hcancel] at hl
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_right g 1) ht.le) hp
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul ht' (min_le_left g 1) hm
    (by norm_num : (0:ℝ) ≤ 1/2)) hv
  linarith only [hl,h₁,h₂]

theorem charge_aggregate (hu : 0 < U) (ht : 0 < c₄) (ht' : c₄ ≤ 1/2)
    (hc : 2*c₄ ≤ unitPrice d b c) (hj : 2*c₄ ≤ c₆) (hg : 0 ≤ gapCost d U b m)
    (hm : MassAt G U b c₅) (hb : 0 < B) (hcount : CountAt G U b c₅ B)
    (hl : LeafBound G Z U b c₅ m c c₆ C a η) (hch : ChainBound G Z U ε b c₄ c₅ a)
    {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) :
    (c₄ / B * min (gapCost d U b m) 1 - (C+1)*a)*h - η*volume d U L ≤
      grandCost Z U h ψ := by
  let z := c₄/B * min (gapCost d U b m) 1 * h - (C*a*h + η*volume d U L)
  have hsum (s : G.Record) (hs : s ∈ leaves G) :
      let f := branch G U b c₅ s ψ
      z * ‖f‖^2 ≤ grandCost Z U h f - c₄ * avg (d := d) f (penalty G U b c₅ s) := by
    let f := branch G U b c₅ s ψ
    have hsec : f ∈ sectorH d L h := branch_sector hψ s
    have hsup : Supported G U b c₅ s f := branch_supported s ψ
    have bound := after_cost hu hc hj hl hh hs hsec hsup
    have hnn : 0 ≤ avg (d := d) f (penalty G U b c₅ s) := by
      rw [avg_penalty]
      have hscale : 0 ≤ G.scale U 0 := div_nonneg (Nat.cast_nonneg _)
        (HubbardSurface.polaronR_pos d hu).le
      exact add_nonneg (mul_nonneg (pow_nonneg hscale _)
        (avg_nonnegative f fun X => pay_nonnegative G hu _ _ _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) hu.le)
          (avg_nonnegative f (J_nonnegative G hu b c₅ s)))
    have hsplit := split_charge (count_on_leaf hcount hh hs hsec hsup) hb ht ht' hnn
      (mul_nonneg (volume_nonnegative G hu s) (sq_nonneg _)) hg
    refine le_trans ?_ bound
    unfold z
    linarith only [hsplit]
  have hs := Finset.sum_le_sum hsum
  rw [← Finset.mul_sum,sum_norms hm,hn,one_pow,mul_one] at hs
  have he := hch.1 h hh ψ hψ hn
  unfold z at hs
  linarith only [hs,he]

end FromZero
