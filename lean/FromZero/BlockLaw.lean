-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ThinSum
public import FromZero.Signed
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ w r : ℝ} {h : ℕ} {ψ : Vec d L}

lemma branch_sum (U b c₅ : ℝ) (ψ : Vec d L) (X : Occupation d L) :
    ∑ s ∈ leaves G, ‖branch G U b c₅ s ψ X‖^2 = ‖ψ X‖^2 := by
  rw [← one_mul (‖ψ X‖^2),← Record.normalized G U b c₅ X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  change ‖(amp G U b c₅ s X : ℂ) * ψ X‖^2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem average_bound {K : ℝ} {f : Occupation d L → ℝ}
    (hψ : ψ ∈ sectorH d L h)
    (hf : ∀ s ∈ leaves G, ∀ X : Occupation d L, X.card = torusSites d L - h →
      amp G U b c₅ s X ≠ 0 → f X ≤ K * (P G U s X + Jcost G U b c₅ s X)) :
    avg (d := d) ψ f ≤ K * leafMean G U b c₅ ψ := by
  unfold leafMean avg
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [← branch_sum G U b c₅ ψ X, Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  by_cases hx : branch G U b c₅ s ψ X = 0
  · simp [hx]
  have hX : X.card = torusSites d L - h := by
    by_contra hn
    exact hx (branch_sector hψ s X hn)
  have he : amp G U b c₅ s X ≠ 0 := fun ha => hx (branch_supported s ψ X ha)
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hf s hs X hX he) (sq_nonneg _)

def markEvents (ψ : Vec d L) (r : ℝ) :=
  ∑ a ∈ G.centers G.k, above ψ (fun X => n G X G.k a) r

lemma markEvents_eq (ψ : Vec d L) (r : ℝ) :
    markEvents G ψ r = avg (d := d) ψ (fun X => topEvents G X r) := by
  unfold markEvents above avg topEvents
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [ind]

/-- In a fixed grid the intermediate fraction and rich lower fraction are
both controlled by a single expectation of the two localization costs.
There is no factor in front of the total charge other than one. -/
theorem block_law (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hw : 1 ≤ G.scale U 0) (hw' : G.scale U 0 ≤ w)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (hr : 0 < r) :
    let H := richSize G U b
    let K := thinConstant d w * G.scale U G.k ^ d.toNat
    r * (markEvents G ψ r - markEvents G ψ H) ≤ K * leafMean G U b c₅ ψ ∧
    (h:ℝ) - 3*(rhoStarConst d * G.scale U G.k ^ d.toNat) * markEvents G ψ H ≤
      K * leafMean G U b c₅ ψ := by
  let H := richSize G U b
  let C := 3*(rhoStarConst d * G.scale U G.k ^ d.toNat)
  let K := thinConstant d w * G.scale U G.k ^ d.toNat
  have hp : avg (d := d) ψ (fun X => r*(topEvents G X r - topEvents G X H)) ≤
      K * leafMean G U b c₅ ψ := by
    refine average_bound G hψ fun s hs X hX hx => ?_
    exact (top_counts G hu hb hs hx hh hX hr).1.trans
      (smallCells_sum G hu hb hw hw' hx (charge_allowed hh hX).1)
  have hq : avg (d := d) ψ (fun X => (h:ℝ)-C*topEvents G X H) ≤
      K * leafMean G U b c₅ ψ := by
    refine average_bound G hψ fun s hs X hX hx => ?_
    exact (top_counts G hu hb hs hx hh hX hr).2.trans
      (smallCells_sum G hu hb hw hw' hx (charge_allowed hh hX).1)
  constructor
  · refine le_trans (le_of_eq ?_) hp
    rw [markEvents_eq,markEvents_eq,avg,avg,avg,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by ring
  · refine le_trans (le_of_eq ?_) hq
    have h1 : ∑ X, ‖ψ X‖^2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2,hn,one_pow]
    rw [markEvents_eq,avg,avg]
    conv_lhs => rw [← one_mul (h:ℝ),← h1,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun X _ => by dsimp only [C,H]; ring

end FromZero
