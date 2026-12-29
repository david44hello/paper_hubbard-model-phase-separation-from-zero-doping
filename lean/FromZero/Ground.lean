-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Uniform
public import FromZero.Sector
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {U r m : ℝ}

lemma ray_slope (hr : 0 < r) (ha : Ray (hubEnergy d U) m r) :
    initial d U = m := by
  have hd : HasDerivAt (fun x : ℝ => m * x) m 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul m
  have he : HasDerivWithinAt (hubEnergy d U) m (Set.Ici 0) 0 := by
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq _ (ha 0 ⟨le_rfl,hr.le⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hx ht
    exact ha x ⟨hx,le_of_lt ht⟩
  exact he.derivWithin (uniqueDiffWithinAt_Ici 0)

lemma conjugated_ground {h : ℕ} (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hg : IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ) {Z : Potential d L} {Y : RotationAt d L}
    {C : ℝ} {depth : ℕ} (hy : Realization (d := d) Y Z U C depth) :
    Y ψ ∈ sectorH d L h ∧ ‖Y ψ‖ = 1 ∧ expect (Z.ham U) (Y ψ) = rawH d L U h := by
  refine ⟨(hy.2.2.1 _ ψ).mpr hg.1,(Y.norm_map ψ).trans hg.2.1,?_⟩
  let A := hubbardModelOp (torusGraph d.toNat L) U
  have heq : conjugate Y A (Y ψ) = Y (A ψ) := by
    change Y (A (Y.symm (Y ψ))) = _
    rw [Y.symm_apply_apply]
  rw [raw_actual U hh,← hy.2.1]
  change expect (conjugate Y A) (Y ψ) = _
  rw [expect, heq, Y.inner_map_map]
  exact hg.2.2

/-- The uniform small-energy estimate of Section 8.1 on all compatible
tori, with one threshold for all charges in the closed interval. -/
theorem uniform_rotated (hu : 0 < U) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (ha : Ray (hubEnergy d U) m r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ h ≤ torusSites d L, holeDensity d L h ≤ r →
      ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
        (sectorH d L h) ψ →
      ∀ Z : Potential d L, ∀ Y : RotationAt d L, ∀ C depth,
        Realization (d := d) Y Z U C depth →
          |grandCost Z U h (Y ψ)| ≤ δ * volume d U L := by
  have hp := HubbardSurface.polaronR_pos d hu
  let η := δ / (2 * polaronR d U ^ 2 * polaronR d U ^ d.toNat)
  have he : 0 < η := by unfold η; positivity
  filter_upwards [uniform_sector (thermoH d U hu) hr.2 ha he,bulk_zero_limit d hu he]
    with L hc hb
  intro inst hev h hh hd ψ hg Z Y C depth hy
  obtain ⟨_,hn,heq⟩ := conjugated_ground hh hg hy
  have hN := torusSites_pos_real d (L := L)
  rw [ground_cost_identity hn heq,ray_slope hr.1 ha,abs_mul,
    abs_of_pos (mul_pos (pow_pos hp 2) hN)]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (hc hev h hh hd) (hb hev))) (by positivity)) ?_
  unfold volume η
  exact le_of_eq (by field_simp; ring)

theorem ground_in_band (h : DensityLaw d) {ν : ℝ} (hn : 0 < ν) (hn' : ν < 1) :
    ∀ᶠ U : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ h ≤ torusSites d L, holeDensity d L h ≤ (1-ν) * critical d U →
      ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
        (sectorH d L h) ψ →
      ∀ Z : Potential d L, ∀ Y : RotationAt d L, ∀ C depth,
        Realization (d := d) Y Z U C depth →
          |grandCost Z U h (Y ψ)| ≤ δ * volume d U L := by
  filter_upwards [h ν hn hn',critical_eventually d,eventually_gt_atTop (0:ℝ)]
    with U hU hc hu
  intro δ hδ
  obtain ⟨m,hm⟩ := hU.2
  exact uniform_rotated hu ⟨mul_pos (sub_pos.mpr hn') hc.1,
    (mul_le_of_le_one_left hc.1.le (by linarith)).trans hc.2⟩ hm hδ

end FromZero
