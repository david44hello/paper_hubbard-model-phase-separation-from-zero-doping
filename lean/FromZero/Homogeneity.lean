-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Price
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {G : Layout d L} {Z : Potential d L}
  {U b c₅ m c c₆ C a η : ℝ}

lemma branch_supported (s : G.Record) (ψ : Vec d L) :
    Supported G U b c₅ s (branch G U b c₅ s ψ) := by
  intro X hx
  change (amp G U b c₅ s X : ℂ) * ψ X = 0
  rw [hx,Complex.ofReal_zero,zero_mul]

lemma branch_sector {h : ℕ} {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (s : G.Record) :
    branch G U b c₅ s ψ ∈ sectorH d L h := by
  intro X hx
  change (amp G U b c₅ s X : ℂ) * ψ X = 0
  rw [hψ X hx,mul_zero]

lemma avg_smul (ψ : Vec d L) (r : ℝ) (f : Occupation d L → ℝ) :
    avg (d := d) ((r:ℂ) • ψ) f = r^2 * avg (d := d) ψ f := by
  rw [avg,avg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  change ‖(r:ℂ) * ψ X‖^2 * f X = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]

lemma cost_smul (ψ : Vec d L) (r : ℝ) (h : ℕ) :
    grandCost Z U h ((r:ℂ) • ψ) = r^2 * grandCost Z U h ψ := by
  simp only [grandCost,expect,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring

/-- Apply the normalized leaf estimate with the actual squared weight of each
branch. Zero branches contribute exactly zero. -/
theorem homogeneous_leaf (hl : LeafBound G Z U b c₅ m c c₆ C a η)
    {h : ℕ} (hh : h ≤ torusSites d L) {s : G.Record} (hs : s ∈ leaves G)
    {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h) (hsup : Supported G U b c₅ s ψ) :
    interface d b (G.scale U 0) c * avg (d := d) ψ (fun X => P G U s X) +
      gapCost d U b m / 2 * interiorVolume G U s * ‖ψ‖^2 +
      c₆ * polaronR d U ^ 2 * U * avg (d := d) ψ (Jcost G U b c₅ s) -
      (C*a*h + η * volume d U L) * ‖ψ‖^2 ≤ grandCost Z U h ψ := by
  by_cases hz : ψ = 0
  · subst ψ
    simp [grandCost, avg, expect]
  have hp := norm_pos_iff.mpr hz
  let r := ‖ψ‖⁻¹
  let f := (r:ℂ) • ψ
  have hf : ‖f‖ = 1 := by
    rw [show f = (r:ℂ) • ψ from rfl,norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hs' : Supported G U b c₅ s f := by
    intro X hx
    change (r:ℂ) * ψ X = 0
    rw [hsup X hx,mul_zero]
  have hv := hl h hh s hs f ((sectorH d L h).smul_mem _ hψ) hs' hf
  unfold f at hv
  rw [avg_smul,avg_smul,cost_smul] at hv
  unfold r at hv
  rw [inv_pow] at hv
  field_simp at hv
  linarith only [hv]

end FromZero
