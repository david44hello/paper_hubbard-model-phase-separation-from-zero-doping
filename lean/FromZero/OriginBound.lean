-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SpatialInput
public import FromZero.AllOrigins
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U τ ν ε η b β c₅ w θ : ℝ} {ψ : Vec d L}
    {Z : Potential d L} {D₀ : Setup} {Y : RotationAt d L}

/-- Four-shifts commute with the circuit. First average over these shifts,
then vary the starting state by every lattice translation. -/
theorem origin_bound (ha : Applies D₀ U Z)
    (hy : Realization (d := d) Y Z U D₀.C D₀.depth)
    (hg : Prescribed G) (hu : 0 < U) (hr : 1 ≤ polaronR d U)
    (hm : mZero d U ≤ kappaConst d + 1)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hbν : 8*b ≤ ν) (ht : TestBand ν ε b β)
    (hw : 1 ≤ G.scale U 0) (hw' : G.scale U 0 ≤ w) (hθ : 0 ≤ θ)
    (he : 0 < η) (hτ : τ ≤ 1)
    (h₁ : edgeCap d * G.scale U 0 / G.scale U G.k *
      (rhoStarConst d + 2*doubleCap d D₀) ≤ goalCost d η β)
    (h₂ : 1536 * D₀.C / G.scale U G.k ≤ goalCost d η β)
    (h₃ : motionCap d * θ * doubleCap d D₀ ≤ goalCost d η β)
    (hf : FewPairs Z U τ (θ * G.sideAt G.k) (goalCost d η β))
    (hp : Paid G Z U b c₅ w τ (goalCost d η β))
    {h : ℕ} (hh : h ≤ torusSites d L) (hd : holeDensity d L h ≤ (1-ν)*critical d U)
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hE : |grandCost Z U h (Y ψ)| ≤ τ * volume d U L) :
    OriginsAt d ψ h U ν ε (G.scale U G.k) η (G.sideAt G.k) := by
  have hδ := goalCost_pos d he ht.positive
  have hv := volume_pos d L hu
  have hc₀ := Sec1.rhoStarConst_pos d
  have hc₁ := unit_volume_pos G hu G.k
  have hC : 0 ≤ D₀.C := by linarith [D₀.hu]
  have hd' := band_volume hu hbν hd
  have hh' : (h:ℝ) ≤ rhoStarConst d * volume d U L :=
    hd'.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hc₀.le (by linarith [hb.1])) hv.le)
  have hs : ∀ t : V d L, Spin.shiftSigns (d := d) (4 • t) (signChoice d (4 • t)) :=
    fun t => validChoice d _
  apply all_origins G hu ht.positive
  intro y
  let φ := shiftBy d y ψ
  obtain ⟨hφ,hφn,hφE⟩ := uniform_cost_translate (validChoice d y) hy hψ
  have hnorm : ‖φ‖ = 1 := hφn.trans hn
  have hcost : |grandCost Z U h (Y φ)| ≤ τ * volume d U L := hφE.symm ▸ hE
  have hcost' := hcost.trans (mul_le_of_le_one_left hv.le hτ)
  have hφsec : Y φ ∈ sectorH d L h := (hy.2.2.1 _ φ).mpr hφ
  have hφY := (Y.norm_map φ).trans hnorm
  obtain ⟨hD,hDY⟩ := both_doublon_bounds ha hy hr hm hh hnorm hcost'
  have hfar := hf h hh (Y φ) hφsec hφY hcost
  have hwidth : 0 < β * topSize G U := mul_pos ht.positive (mul_pos hc₀ (pow_pos hc₁ _))
  have herr := average_budget G hg hu hwidth hr hC hθ hy hh hh' hφ hnorm hD hDY h₁ h₂ h₃ hfar hs
  refine shift_grid_bounds G (c₅ := c₅) hg hu hy hb ht hw hw' hh hφ hnorm hδ hs ?_ herr
  intro t
  obtain ⟨hχ,hχn,hχE⟩ := uniform_cost_translate (hs t) hy hφ
  refine hp h hh hd' _ ((hy.2.2.1 _ _).mpr hχ) ((Y.norm_map _).trans (hχn.trans hnorm)) ?_
  rw [shifted,hχE]
  exact hcost

end FromZero
