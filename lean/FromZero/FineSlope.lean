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

/-- The mixed ramp charges the gradient only in its enlarged transition
interval. The path contribution retains the full scaled rate. -/
private lemma fine_mixed_slope {v v' W m g p : ℝ}
    (hb : 0 < b) (hm : 0 < M) (hv : |v'-v| ≤ b/80)
    (hs : |v'-v|^2 ≤ M*m / W^2 + M*p / W^2)
    (hmg : m ≤ g) (hp : 0 ≤ p) :
    (ramp (8*v/b - 1) - ramp (8*v'/b - 1))^2 ≤
      (if b/9 ≤ v ∧ v ≤ b then mixRate b M W else 0) * g +
      mixRate b M W * p := by
  have hr : 0 ≤ mixRate b M W :=
    div_nonneg (mul_nonneg (sq_nonneg _) hm.le) (sq_nonneg _)
  rw [sq_abs] at hs
  refine (ramp_mixed hb hv).trans ?_
  by_cases ht : b/9 ≤ v ∧ v ≤ b
  · simp only [ite_eq_left ht]
    calc
      _ ≤ (16/b)^2 * (M*m / W^2 + M*p / W^2) :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = mixRate b M W * m + mixRate b M W * p := by
        simp only [mixRate,div_eq_mul_inv]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmg hr) le_rfl
  · simp only [ite_eq_right ht,zero_mul,zero_add]
    exact mul_nonneg hr hp

/-- The occupied ramp uses the roughness bound on the small displacement
and charges the unrestricted path contribution at rate `8192*M`. -/
private lemma fine_occupied_slope {v v' m g p : ℝ}
    (hm : 0 < M) (hn : (v'-v)^2 ≤ M * (m+p))
    (h₀ : 0 ≤ m) (hs : M*m ≤ (1/1000)^2) (hmg : m ≤ g) (hp : 0 ≤ p) :
    (ramp (32*v - 1) - ramp (32*v' - 1))^2 ≤
      (if 1/40 ≤ v ∧ v ≤ 1/15 then 8192*M else 0) * g +
      8192*M * p := by
  rw [mul_add] at hn
  refine (ramp_occupied hn (mul_nonneg hm.le hp) (mul_nonneg hm.le h₀) hs).trans ?_
  by_cases ht : 1/40 ≤ v ∧ v ≤ 1/15
  · simp only [ite_eq_left ht,mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hmg (by positivity)) le_rfl
  · simp only [ite_eq_right ht,zero_mul,zero_add]
    exact le_of_eq (mul_assoc _ _ _).symm

/-- Proposition 5.3. The two auxiliary angles share a gradient bound
and a path bound, with the gradient rates localized at the first endpoint. -/
theorem fine_slope (hu : 0 < U) (hb : 0 < b) (hm : 0 < M)
    (hg : Prescribed G) (h : profileControl r M K G) (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (ha : allowed (defects (d := d) X)) (hr : readyAt G r U b c M S j)
    (hQ : Perturbation.Supported (d := d) r Q) (he : changes (d := d) Q q X Y) :
    let β := fun V => ramp (8 * u G U V j x / b - 1)
    let γ := fun V => ramp (32 * n G V j x - 1)
    (β X - β Y)^2 + Real.cos (β X)^2 * (γ X - γ Y)^2 ≤
      fineSmall G U b M j x X * (∑ y ∈ Q, gradAt r G j x X y) +
      finePath b M (width G U j) * pathSum r G j x X Q q := by
  intro β γ
  obtain ⟨hv,m,h₀,h₁,h₂,hn,hs⟩ := scaled_split hu hg h hj hx ha hQ he
  obtain ⟨_,_,_,_,h₈₀,_,_,hrough⟩ := hr
  have hp := pathSum_nonneg ha r G j x Q q
  have hsmall : M*m ≤ (1/1000)^2 :=
    (mul_le_mul_of_nonneg_left h₁ hm.le).trans hrough
  have hβ := fine_mixed_slope hb hm (hv.trans h₈₀) hs h₂ hp
  have hγ := fine_occupied_slope hm hn h₀ hsmall h₂ hp
  have hcos : Real.cos (β X)^2 * (γ X - γ Y)^2 ≤ (γ X - γ Y)^2 :=
    mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one _)
  refine (add_le_add hβ (hcos.trans hγ)).trans_eq ?_
  simp only [fineSmall,fineGeom,finePath,add_mul]
  exact add_add_add_comm _ _ _ _

end FromZero.Record
