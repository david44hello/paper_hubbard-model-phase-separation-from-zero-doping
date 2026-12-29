-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CircuitProof
public import RegistrySolution
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim}

/-- Fix the circuit parameters before choosing the localization constants.
All subsequent scale choices and the rapid rate use these same parameters. -/
def CostAt (d : Dim) (D : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ a lim, ProductGrid.Chain d D a lim ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c₅ ∈ Set.Ioc (0:ℝ) (lim c₄),
    ∀ᶠ S : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ U : ℝ in atTop, ProductGrid.SmallCost d D a b c₅ S U C M

def Estimates (d : Dim) (D : Setup) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ c c₆ : ℝ, 0 < c ∧ 0 < c₆ ∧
    ∃ a lim, ProductGrid.Chain d D a lim ∧ ProductGrid.Leaf d D a lim b₀ c c₆

theorem cost_at_setup {D : Setup} (hl : Estimates d D) : CostAt d D := by
  have hmass := mass_law d
  have hv := void_law d
  obtain ⟨b₀,hb₀,c,c₆,hc,hj,a,lim,chain,leaf⟩ := hl
  refine ⟨b₀,hb₀,a,lim,chain,?_⟩
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt hb₀.2⟩
  obtain ⟨M,hm,cmax,hmax,hL⟩ := leaf b hb
  have hbp := hb.1
  have hprice : 0 < unitPrice d b c := by unfold unitPrice; positivity
  refine ⟨M,hm,min cmax (min (unitPrice d b c/2) (c₆/2)),by positivity,?_⟩
  intro c₄ ht c₅ ht₅
  obtain ⟨ht,hcmax⟩ := ht
  rw [le_min_iff,le_min_iff] at hcmax
  have ht' : 2*c₄ ≤ unitPrice d b c := by linarith only [hcmax.2.1]
  have ht'' : 2*c₄ ≤ c₆ := by linarith only [hcmax.2.2]
  have h₅ : c₅ ∈ Set.Ioc (0:ℝ) 1 := ⟨ht₅.1,ht₅.2.trans (chain.1 c₄ ht).2⟩
  filter_upwards [chain.2 b hb' M hm c₄ ht c₅ ht₅, hL c₄ ⟨ht,hcmax.1⟩ c₅ ht₅,
    hv b hb' M hm c₅ h₅] with S hch hleaf hv
  obtain ⟨C,hC,hleaf⟩ := hleaf
  refine ⟨(C+1)/c₄,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),radius_large d,hch.2,hleaf,hv,
    critical_eventually d,initial_exists d] with U hu hr hc' hl hv hcrit hi
  have hp := zero_lt_one.trans_le hu
  have hx : (1-8*b)*critical d U ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨mul_pos (by linarith [hb'.2]) hcrit.1,?_⟩
    exact (mul_lt_of_lt_one_left hcrit.1 (by linarith [hb.1])).trans_le hcrit.2
  obtain ⟨m,hm'⟩ := support_exists (thermodynamicH d hp).2.1 hx
  have hs := scaled_contact (b := b) hp hb' hcrit hm'
  have hg := contact_gap_nonneg (b := b) hp hb' hcrit hm' hi
  intro k η he
  have hδ : 0 < c₄*η/2 := by positivity
  refine ⟨c₄*η/2,hδ,?_⟩
  filter_upwards [hl _ hs k _ hδ] with L hl
  intro inst Z hZ G hG hpr
  have hG' : rangeOf G M G.k U S := ⟨hG.1,hG.2.1,rfl,hG.2.2.2⟩
  refine ⟨hv L G hG',?_⟩
  intro k' hk' _ ψ hψ hn he
  exact small_bound hu hr hG.1.2.2.2.1 ht ht' ht'' hg (hmass L G U b c₅)
    (hl Z hZ G hG hpr) (hc' L Z hZ G hG' hpr) hk' hψ hn he

def setupFor (d : Dim) := (available_of_circuit (finite_circuit d)).choose

theorem setup_available (d : Dim) : ∀ᶠ U : ℝ in atTop, available d (setupFor d) U :=
  (available_of_circuit (finite_circuit d)).choose_spec

theorem construction_of_estimates (h : Estimates d (setupFor d)) : FixedConstruction d :=
  ⟨setupFor d,setup_available d,h⟩

theorem fixed_energy (h : ∀ d, Estimates d (setupFor d)) :
    theorem_7_1 ∧ theorem_1_1 ∧ corollary_1_2 :=
  energy_at_fixed_setup fun d => construction_of_estimates (h d)

end FromZero
