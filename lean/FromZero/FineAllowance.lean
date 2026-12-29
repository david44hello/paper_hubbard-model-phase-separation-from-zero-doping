-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PayLocal
public import FromZero.FineGeometry
public import FromZero.FineSlope
public import FromZero.FineMoney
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

lemma fine_rates_nonneg (hm : 0 < M) (G : Layout d L) (U b : ℝ)
    (j : ℕ) (x : V d L) (X : Occupation d L) :
    0 ≤ fineSmall G U b M j x X ∧ 0 ≤ finePath b M (width G U j) := by
  unfold fineSmall fineGeom finePath mixRate
  exact ⟨add_nonneg (by split <;> positivity) (by split <;> positivity),by positivity⟩

lemma fine_pays (hu : 4 ≤ U) (hc : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 < M) (hk : 0 < K) (h : profileControl r M K G)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hcond : fineCondition G U b)
    (hg : Prescribed G) (hx : x ∈ G.centers 0)
    (ha : allowed (defects (d := d) X)) (hs : readyAt G r U b c M S 0) :
    let β := fun V => ramp (8 * u G U V 0 x / b - 1)
    let γ := fun V => ramp (32 * n G V 0 x - 1)
    pays (d := d) U ε C₀ r X (fun Y =>
      (β X - β Y)^2 + Real.cos (β X)^2 * (γ X - γ Y)^2)
      (fineBill G U ε (fineCap d r M K C₀ b) 0 x X) := by
  intro β γ
  have hu' : 0 < U := by linarith only [hu]
  obtain ⟨h₁,h₂⟩ := fine_rates_nonneg hm G U b 0 x X
  refine ⟨_,_,base_nn ha r G 0 x zero_le_one h₁ h₂,tail_nn ha r G 0 x zero_le_one h₂,?_,?_⟩
  · obtain ⟨hJ,hN⟩ := paths_nn G 0 x X
    have hρ := Sec1.rhoStarConst_pos d
    have hd : 0 ≤ gradientConstant r (rhoStarConst d) := by unfold gradientConstant; positivity
    have hd₀ : 0 ≤ gradientConstant r (1/4) := by unfold gradientConstant; positivity
    have hA : 0 ≤ (16/b)^2 * M / rhoStarConst d^2 := by positivity
    exact fine_arithmetic (totalCost_ge d hc) hk.le hA hd hd₀ hm.le hJ hN
      (epsilon_range hu hε) h₂ (fine_path_le hu' hs.1 hm b) (1/40 ≤ n G X 0 x)
      (fine_geom_total hu' hb hm r hs.1 hcond hx X)
      (total_base ha r G 0 x zero_le_one _ h₂) (total_tail ha h 0 x zero_le_one h₂)
  intro Q hQ q Y he
  rw [sum_angle_fees,one_mul]
  exact fine_slope hu' hb.1 hm hg h (Nat.zero_le _) hx ha hs hQ he

def blockDebit (G : Layout d L) (r : ℕ) (U b c ε C₀ M K S : ℝ) : ReadCost d L :=
  fun j x m X => multiplier r * debit G U b c ε
    (geomConst d r M C₀) (pathConst d r M K C₀ S) (fineCap d r M K C₀ b) j x m X

lemma blockDebit_none (G : Layout d L) (r : ℕ) (U b c ε C₀ M K S : ℝ)
    (j : ℕ) (x : V d L) (X : Occupation d L) :
    blockDebit G r U b c ε C₀ M K S j x .none X = 0 := by simp [blockDebit,debit_none]

end FromZero.Record
