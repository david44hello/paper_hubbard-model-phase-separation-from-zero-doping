-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MeanDebit
public import FromZero.FineAllowance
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

theorem single_read (hu : 4 ≤ U) (hc : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hr : 3 ≤ r) (hz : Z.good U C₀ ε r)
    (hm : 0 < M) (hk : 0 < K) (hcontrol : profileControl r M K G)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hcond : fineCondition G U b)
    (hg : Prescribed G) (hready : ∀ j ≤ G.k, readyAt G r U b c M S j)
    (hh : h ≤ torusSites d L) :
    LocalPrice G Z U b c h (blockDebit G r U b c ε C₀ M K S) := by
  intro j hj x hx φ hφ
  let A := geomConst d r M C₀
  let B := pathConst d r M K C₀ S
  let F := fineCap d r M K C₀ b
  have hu' : 0 < U := by linarith only [hu]
  have hp := pay_local hu hr hc hε hz (norm_weights hj hx U b c)
    (meanDebit G U b c ε A B F j x) (by
      intro X hX
      refine factor_covered hu' hg hcontrol hb hj hx hX (hready j hj)
        (main_pays hu hc hε hm hk hcontrol hb hr hg hj hx hX (hready j hj)) ?_
      intro he
      subst j
      exact fine_pays hu hc hε hm hk hcontrol hb hcond hg hx hX (hready 0 (Nat.zero_le _))) hh hφ
  rw [← debit_price hj hx] at hp
  have hav (m : Mark) :
      avg (d := d) (outcome G U b c j x m φ) (blockDebit G r U b c ε C₀ M K S j x m) =
        multiplier r * avg (d := d) (outcome G U b c j x m φ) (debit G U b c ε A B F j x m) :=
    avg_times _ _ _
  simp only [hav,Finset.sum_sub_distrib,← Finset.mul_sum]
  exact (sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp hp).trans_eq (add_comm _ _)))

end FromZero.Record
