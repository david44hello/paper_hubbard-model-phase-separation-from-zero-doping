-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SharpMarks
public import FromZero.AllHoles
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}


open WeakExchange.Absorb Whitney Clean
variable {r : ℕ} {a : V d L} {T : SetOfSites d L} {ψ : Vec d L} {k : ℕ}

def band (G : Layout d L) (t : G.Record) (r : ℕ) (a : V d L) :=
  a ∈ corners d L G.q ∧ withinDist d L G.q (phase G t) (r-3) a ∧
    ¬withinDist d L G.q (phase G t) (r-8) a

lemma band_cells (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (ha : band G t r a) :
    neighborhood d G.q 1 a ⊆ F G t ∩ thick G (N G t) (G.M+4) := by
  intro z hz
  have hc := neighborhood_subset_corners G.grid.divides ha.1 hz
  have hd := (mem_neighborhood_iff G.grid.positive G.grid.divides ha.1 hc).mp hz
  have hne : (phase G t z).rich := by
    by_contra hn
    exact ha.2.2 (withinDist_mono (by omega : 0 + 1 ≤ r-8)
      (withinDist_step hd ((withinDist_zero_iff hc).mpr hn)))
  rw [← base_corners] at hc
  rw [Whitney.torusMaxDist_comm] at hd
  exact Finset.mem_inter.mpr ⟨(rich_iff G t z).mp hne,
    (within_iff t _ hc).mp (withinDist_mono (by omega : r-3+1 ≤ G.M+4)
      (withinDist_step hd ha.2.1))⟩

lemma band_in (hm : r+10 ≤ G.M) (ha : band G t r a) (hr : 10 ≤ r) :
    enlarged d L G.q a ⊆ collar G t := by
  rw [enlarged_eq_nearCube_one G.grid.positive G.grid.divides ha.1]
  intro z hz
  obtain ⟨y,hy,hzy⟩ := Finset.mem_biUnion.mp hz
  have hc := neighborhood_subset_corners G.grid.divides ha.1 hy
  have he : foot G z = y := (Whitney.eq_cornerOf_of_mem_cube G.grid.divides hc hzy).symm
  have hd := (mem_neighborhood_iff G.grid.positive G.grid.divides ha.1 hc).mp hy
  rw [Whitney.torusMaxDist_comm] at hd
  have hf := (Finset.mem_inter.mp (band_cells hr hm ha hy)).1
  rw [← base_corners] at hc
  have hh := (within_iff t _ hc).mp (withinDist_step hd ha.2.1)
  exact full_in_collar (he.symm ▸ hf) (he.symm ▸ hh) (by omega)

def richCap (G : Layout d L) (U : ℝ) :=
  3 * (6:ℝ)^d.toNat * rhoStarConst d * G.scale U 0 ^ d.toNat

lemma band_cap (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (ha : band G t r a) :
    ∑ x ∈ enlarged d L G.q a, realProb d X x ≤ richCap G U := by
  rw [enlarged_eq_nearCube_one G.grid.positive G.grid.divides ha.1]
  refine (near_full_price hu hg hb ht hX (band_cells hr hm ha)).trans ?_
  have hc : ((neighborhood d G.q 1 a).card:ℝ) ≤ 3^d.toNat := by
    exact_mod_cast neighborhood_card (d := d) (q := G.q) (r := 1) a
  have hp := Sec1.rhoStarConst_pos d
  have hs := unit_volume_pos G hu 0
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (by positivity : (0:ℝ) ≤ 2^d.toNat)) (by positivity :
      0 ≤ 3 * (rhoStarConst d * G.scale U 0 ^ d.toNat))).trans_eq ?_
  rw [← mul_pow,show (2:ℝ)*3 = 6 by norm_num,richCap]
  ring

def bandExtra (G : Layout d L) (t : G.Record) (ψ : Vec d L) (a : V d L) :=
  ∑ x ∈ Absorb.fiveCube d L G.q a ∩ collar G t, avg (d := d) ψ (fun X => partnered d X x)

lemma avg_partner_nn (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (x : V d L) : 0 ≤ avg (d := d) ψ (fun X => partnered d X x) := by
  refine Finset.sum_nonneg fun X _ => ?_
  by_cases he : ψ X = 0
  · simp [he]
  exact mul_nonneg (sq_nonneg _) (partnered_nn
    (charge_allowed hk (by_contra fun h => he (hψ X h))).1 x)

lemma bandExtra_nn (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (t : G.Record) (a : V d L) : 0 ≤ bandExtra G t ψ a :=
  Finset.sum_nonneg fun x _ => avg_partner_nn hk hψ x

end FromZero.Leaf
