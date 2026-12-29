-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadBound
public import FromZero.SeedMultiplier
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

def goodBlockPrice (D : Setup) (G : Layout d L) (Z : Potential d L)
    (U b c M K S : ℝ) :=
  1 ≤ G.scale U 0 ∧
  (∀ m : Mark, m ≠ .full → 1 ≤ seedNodeWeight G U b c 0 m) ∧
  ∀ h ≤ torusSites d L,
    LocalPrice G Z U b c h (blockDebit G D.s₀ U b c (D.C/U) D.C₀ M K S)

/-- Choose all constants of the single-read estimate before the
width and the repulsion. The estimate holds at any depth. -/
theorem read_uniform (d : Dim) (D : Setup) :
    ∃ M K : ℝ, 0 < M ∧ 0 < K ∧
    ∀ b ∈ Set.Ioc (0:ℝ) (1/8), ∀ c ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop,
      ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L,
      Applies D U Z → ∀ G : Layout d L, Prescribed G → G.growth U →
      G.scale U 0 ∈ Set.Icc S (S+1) → goodBlockPrice D G Z U b c M K S := by
  obtain ⟨C,M,K,hc,hm,hk,hprofile⟩ := profile_control d D.s₀ D.hs
  refine ⟨M,K,hm,hk,?_⟩
  intro b hb c hcc
  filter_upwards [ready_eventual d D.s₀ hm (zero_lt_one.trans_le hc) hb hcc,
    fine_eventual d hb.1,base_weight_large d hb.1 hcc.1] with S hs hf ht
  filter_upwards [hs] with U hu
  intro L inst Z hz G hg hg' hS
  have h₀ := D.hu.trans hz.1
  have hU : 0 < U := by linarith only [h₀]
  have hε : D.C / U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith only [D.hu]) hU.le,(div_le_one hU).mpr hz.1⟩
  obtain ⟨hq,hready⟩ := hu L G hg' hS
  exact ⟨(hready 0 (Nat.zero_le _)).1,ht L G U hS.1,fun _ hh =>
    single_read h₀ D.hc hε D.hs hz.2.2.1 hm hk (hprofile L G hq) hb
      (hf L G U hS.1) hg hready hh⟩

end FromZero.Record
