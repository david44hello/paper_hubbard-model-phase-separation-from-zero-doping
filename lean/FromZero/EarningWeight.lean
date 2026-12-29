-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneZone
public import FromZero.NearWeight
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
variable {d : Dim}
open FromZero FromZero.Labels FromZero.Leaf FromZero.Patch
open Join Restore Coherent Absorb CellSurface
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V d L) → ℝ}
    {ψ : Vec d L} {P : Recorded d L n} {f : Ensemble d L}


def earningFactor (d : Dim) (M : ℕ) := ((2*M+1:ℕ):ℝ)^d.toNat * (7:ℝ)^d.toNat

lemma earn_location (hr : r+10 ≤ G.M) (F : Heat.Family (Fin n) d L) :
    G.earning s r R C₂ F ⊆ FromZero.Labels.F G s ∩ thick G (N G s) G.M := by
  intro z hz
  obtain ⟨hc,hf,hd,_⟩ := Finset.mem_filter.mp hz
  rw [← base_corners] at hc
  exact Finset.mem_inter.mpr ⟨hf,(within_iff s _ hc).mp (withinDist_mono (by omega) hd)⟩

lemma earn_neighbors (hu : 0 < U) (hm : r+10 ≤ G.M)
    (F : Heat.Family (Fin n) d L) (X : Occupation d L) :
    (((G.earning s r R C₂ F).biUnion (neighborhood d G.q 3)).card:ℝ) ≤
      earningFactor d G.M * FromZero.Labels.P G U s X := by
  let E := G.earning s r R C₂ F
  have he : (E.card:ℝ) ≤ ((2*G.M+1:ℕ):ℝ)^d.toNat * FromZero.Labels.P G U s X :=
    (Nat.cast_le.mpr (Finset.card_le_card (G.earn_location hm F))).trans
      (FromZero.boundary_volume G hu s X G.M)
  have hs : (E.biUnion (neighborhood d G.q 3)).card ≤ E.card * 7^d.toNat := by
    refine Finset.card_biUnion_le.trans ?_
    simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum (s := E) fun a _ =>
      neighborhood_card (d := d) (L := L) (q := G.q) (r := 3) a
  refine (show ((E.biUnion (neighborhood d G.q 3)).card:ℝ) ≤ E.card * (7:ℝ)^d.toNat by
    exact_mod_cast hs).trans ?_
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by unfold earningFactor; ring)

lemma earn_weight (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : s ∈ FromZero.Labels.leaves G) {k : ℕ} (hk : k ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L k) (hs : Supported G U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (hm : r+10 ≤ G.M) (F : Heat.Family (Fin n) d L) (B : Region d L) :
    let T := (G.earning s r R C₂ F).biUnion (neighborhood d G.q 3)
    (filled B (pureState (d := d) ψ hn)).avg (localVacancies (T.biUnion (cube G.q))) ≤
      nearRate d (G.scale U 0) (earningFactor d G.M) *
        FromZero.avg (d := d) ψ (FromZero.Labels.P G U s) +
      4 * FromZero.avg (d := d) ψ (FromZero.Leaf.selected (FromZero.Leaf.collar G s)) := by
  intro T
  refine (vacancy_upper B _ hn).trans ?_
  rw [defect_expect,← Clean.avg_times,← Clean.avg_times,← Clean.avg_plus]
  exact Clean.avg_mono_on fun X hx =>
    near_defects hu hg hb ht (fun he => hx (hs X he))
      (charge_allowed hk (by_contra fun he => hx (hψ X he))).1
      (G.earning_near hm F) (G.earn_neighbors hu hm F X)

end ExactHubbard.Layout
