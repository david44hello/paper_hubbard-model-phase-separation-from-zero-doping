-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BlockArithmetic
public import FromZero.ScaledMotion
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match

def geomRate (d : Dim) (M : ℝ) := 64 * Real.exp 4 / rhoStarConst d^2 * M
def pathRate (d : Dim) (M D : ℝ) := 64 * Real.exp (2*D) / rhoStarConst d^2 * M

def baseAt (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L)
    (P α β : ℝ) (y : V d L) :=
  P * (α * gradAt r G j x X y + β * pathAt G j x X y)

def tailAt (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L)
    (P β : ℝ) (y : V d L) :=
  P * (β * insertAt r G j x X y)

lemma response_nonneg (G : Layout d L) (U b c : ℝ) (j : ℕ) (x : V d L)
    (X : Occupation d L) : 0 ≤ responseWeight G U b c j x X := by
  have hv : 0 ≤ G.scale U j ^ (2*d.toNat) := by rw [pow_mul']; exact sq_nonneg _
  exact mul_nonneg (div_nonneg (sq_nonneg _) hv) (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma sum_angle_fees (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L)
    (P α β : ℝ) (Q : SetOfSites d L) (q : Bool) :
    (∑ y ∈ Q, (baseAt r G j x X P α β y + if q then 0 else tailAt r G j x X P β y)) =
      P * (α * (∑ y ∈ Q, gradAt r G j x X y) + β * pathSum r G j x X Q q) := by
  simp only [pathSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases q <;> simp [baseAt,tailAt,mul_add,add_assoc]

theorem mainAngle_sites (hu : 0 < U) (hg : Prescribed G) (h : profileControl r M K G)
    (hm : 0 < M) (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (ha : allowed (defects (d := d) X)) (hr : readyAt G r U b c M S j) :
    let P := responseWeight G U b c j x X
    let α := geomRate d M
    let β := pathRate d M (responseBound d r M (S+1))
    coversAngle (d := d) r (mainAngle G U b c j x) X
      (baseAt r G j x X P α β) (tailAt r G j x X P β) := by
  intro P α β Q hQ q Y he
  obtain ⟨hv,m,h₀,h₁,h₂,_,h₃⟩ := scaled_split hu hg h hj hx ha hQ he
  obtain ⟨_,_,ht,_,_,hD,hs,_⟩ := hr
  have hw : 0 ≤ G.steep U b c j := Real.sqrt_nonneg _
  have ht' := mul_nonneg hm.le (pathSum_nonneg ha r G j x Q q)
  have hs' := (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hm.le) (sq_nonneg (width G U j)))
    (sq_nonneg (G.steep U b c j))).trans hs
  have h₄ := angle_scaled hu ht (mul_nonneg hm.le h₀) ht' h₃ hs'
    ((mul_le_mul_of_nonneg_left hv hw).trans hD)
  rw [sum_angle_fees]
  refine h₄.trans ?_
  change P * (_ * (M * m) + _ * (M * pathSum r G j x X Q q)) ≤ _
  rw [← mul_assoc _ M m,← mul_assoc _ M (pathSum r G j x X Q q)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) le_rfl)
    (response_nonneg G U b c j x X)

end FromZero.Record
