-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafDebits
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
variable {A B F : ℝ}

/-- Proposition 5.3. The density ramp uses the volume gradient estimate,
with one inverse volume remaining from the squared width. The count ramp
uses the level-zero estimate. Both contributions vanish below the fine
count threshold. -/
theorem fine_geom_total (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hm : 0 < M)
    (r : ℕ) (hs : 1 ≤ G.scale U 0) (hc : fineCondition G U b) (hx : x ∈ G.centers 0)
    (X : Occupation d L) :
    let A := (16/b)^2 * M / rhoStarConst d^2
    let D := gradientConstant r (rhoStarConst d)
    let D₀ := gradientConstant r (1/4)
    polaronR d U ^ 2 * (fineSmall G U b M 0 x X * ∑ y, gradAt r G 0 x X y) ≤
      if 1/40 ≤ n G X 0 x then (A * D + 8192 * M * D₀) / G.scale U 0 ^ 2 else 0 := by
  intro A D D₀
  have hρ := Sec1.rhoStarConst_pos d
  have hw : 0 < width G U 0 := zero_lt_one.trans_le hc.1
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D gradientConstant; positivity
  have hD₀ : 0 ≤ D₀ := by unfold D₀ gradientConstant; positivity
  have hmin (hv : b/9 ≤ u G U X 0 x) : 1/40 ≤ n G X 0 x :=
    hc.2.trans ((le_div_iff₀ hw).mp hv)
  by_cases hn : 1/40 ≤ n G X 0 x
  · rw [ite_eq_left hn,add_div,fineSmall,fineGeom,
      mul_left_comm (polaronR d U ^ 2),add_mul]
    apply add_le_add
    · by_cases hv : b/9 ≤ u G U X 0 x ∧ u G U X 0 x ≤ b
      · rw [ite_eq_left hv]
        have hv' : u G U X 0 x ≤ 4 := hv.2.trans (hb.2.trans (by norm_num))
        have hmass : n G X 0 x ≤ 4 * rhoStarConst d * G.scale U 0 ^ d.toNat := by
          rw [mul_assoc]
          exact (div_le_iff₀ hw).mp hv'
        have hgrad : polaronR d U ^ 2 * (∑ y, gradAt r G 0 x X y) ≤
            D / G.scale U 0 ^ 2 * G.scale U 0 ^ d.toNat :=
          grad_sum_volume r (Nat.zero_le G.k) hx hu hs le_rfl hρ
            (markProb (bare (d := d)) (defects (d := d) X)) hmass
        have hrate : mixRate b M (width G U 0) * G.scale U 0 ^ d.toNat ≤ A := by
          have hV : 1 ≤ G.scale U 0 ^ d.toNat := one_le_pow₀ hs
          have hp := zero_lt_one.trans_le hV
          rw [mixRate,width,mul_pow,← div_div,sq (G.scale U 0 ^ d.toNat),
            ← div_div,div_mul_cancel₀ _ hp.ne']
          exact div_le_self hA hV
        have hmix : 0 ≤ mixRate b M (width G U 0) := by
          unfold mixRate
          positivity
        refine (mul_le_mul_of_nonneg_left hgrad hmix).trans ?_
        rw [← mul_assoc,mul_right_comm,mul_div_assoc A]
        exact mul_le_mul_of_nonneg_right hrate (div_nonneg hD (sq_nonneg _))
      · rw [ite_eq_right hv,zero_mul]
        exact div_nonneg (mul_nonneg hA hD) (sq_nonneg _)
    · by_cases ht : 1/40 ≤ n G X 0 x ∧ n G X 0 x ≤ 1/15
      · rw [ite_eq_left ht,mul_div_assoc (8192*M)]
        have hmass : n G X 0 x ≤ 1 := ht.2.trans (by norm_num)
        have hgrad := grad_sum_zero r hx hu
          (markProb (bare (d := d)) (defects (d := d) X)) hmass
        refine mul_le_mul_of_nonneg_left (hgrad.trans_eq ?_) (by positivity)
        unfold D₀ gradientConstant
        ring
      · rw [ite_eq_right ht,zero_mul]
        exact div_nonneg (mul_nonneg (by positivity) hD₀) (sq_nonneg _)
  · have hv : ¬ b/9 ≤ u G U X 0 x := fun h => hn (hmin h)
    simp only [fineSmall,fineGeom,hv,hn,false_and,ite_false,zero_add,zero_mul,mul_zero,le_refl]

end FromZero.Record
