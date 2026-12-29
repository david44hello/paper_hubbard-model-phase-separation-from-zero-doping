-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NodeMass
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {s : G.Record} {j : ℕ} {x : V d L} {U b c : ℝ} {Z : Potential d L}
    {h : ℕ} {F : ReadCost d L} {ψ : Vec d L}

def LocalPrice (Z : Potential d L) (U b c : ℝ) (h : ℕ) (F : ReadCost d L) : Prop :=
  ∀ j ≤ G.k, ∀ x ∈ G.centers j, ∀ φ ∈ sectorH d L h,
    (∑ m ∈ labels j, let f := outcome G U b c j x m φ
      grandCost Z U h f - avg (d := d) f (F j x m)) ≤ grandCost Z U h φ

def reserve (Z : Potential d L) (U b c : ℝ) (h : ℕ) (F : ReadCost d L)
    (ψ : Vec d L) (s : G.Record) :=
  let f := branch G U b c s ψ
  grandCost Z U h f - avg (d := d) f (accumulated G F s)

lemma reserve_one (hF : ∀ i a X, F i a .none X = 0) (hl : LocalPrice G Z U b c h F)
    (hψ : ψ ∈ sectorH d L h) (s : G.Record) (j : ℕ) (hj : j ≤ G.k)
    (x : V d L) (hx : x ∈ G.centers j) (hs : G.tag s j x = .none) :
    ∑ t ∈ batch G s j {x}, reserve G Z U b c h F ψ t ≤ reserve G Z U b c h F ψ s := by
  rw [single_batch G hj hs]
  simp only [reserve,avg,write_localized G hj hx hs,write_sum G hj hx hs F hF,
    mul_add,Finset.sum_add_distrib,← sub_sub]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := labels j) (t := Finset.univ)
    (f := fun m X => ‖outcome G U b c j x m (branch G U b c s ψ) X‖^2 *
      accumulated G F s X)]
  simp_rw [← Finset.sum_mul,outcome_mass G hj hx]
  exact sub_le_sub (hl j hj x hx _ (branch_sector hψ s)) le_rfl

lemma empty_vector (U b c : ℝ) (ψ : Vec d L) :
    branch G U b c (fun _ _ => .none) ψ = ψ := by
  ext X
  change (amp G U b c (fun _ _ => .none) X:ℂ) * ψ X = _
  simp [amp,factor]

theorem localize (hF : ∀ i a X, F i a .none X = 0) (hl : LocalPrice G Z U b c h F)
    (hψ : ψ ∈ sectorH d L h) :
    ∑ s ∈ leaves G, reserve G Z U b c h F ψ s ≤ grandCost Z U h ψ := by
  refine (read_sum G _ (reserve_one G hF hl hψ)).trans_eq ?_
  simp [reserve,empty_vector,avg,accumulated,hF]

def FitsPrice (U b c₄ c a : ℝ) (h : ℕ) (F : ReadCost d L) : Prop :=
  ∀ s ∈ leaves G, ∀ X : Occupation d L, X.card = torusSites d L - h →
    amp G U b c s X ≠ 0 → accumulated G F s X ≤ c₄ * penalty G U b c s X + a*h

/-- A local estimate on the labels of one block suffices if the total
assigned price on each terminal branch fits the prescribed allowance. -/
theorem chain_cost {c₄ a : ℝ} (hF : ∀ i z X, F i z .none X = 0)
    (hl : LocalPrice G Z U b c h F) (hf : FitsPrice G U b c₄ c a h F)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) :
    (∑ s ∈ leaves G, let f := branch G U b c s ψ
      grandCost Z U h f - c₄ * avg (d := d) f (penalty G U b c s)) - a*h ≤
    grandCost Z U h ψ := by
  have he : ∑ s ∈ leaves G, ‖branch G U b c s ψ‖^2 = 1 := by
    rw [sum_norms (mass_law d L G U b c),hn,one_pow]
  refine le_trans ?_ (localize G hF hl hψ)
  conv_lhs => rw [← mul_one (a*h),← he,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s hs => ?_
  let f := branch G U b c s ψ
  have hb : avg (d := d) f (accumulated G F s) ≤
      c₄ * avg (d := d) f (penalty G U b c s) + (a*h) * ‖f‖^2 := by
    rw [avg,avg,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases hx : f X = 0
    · simp [hx]
    have hc : X.card = torusSites d L - h :=
      by_contra fun he => hx (branch_sector hψ s X he)
    have hu : amp G U b c s X ≠ 0 := fun hh => hx (branch_supported s ψ X hh)
    linarith only [mul_le_mul_of_nonneg_left (hf s hs X hc hu) (sq_nonneg ‖f X‖)]
  rw [sub_sub]
  exact sub_le_sub le_rfl hb

end FromZero.Record
