-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BlockLaw
public import FromZero.Prescribed
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ w r C ν ε : ℝ} {h : ℕ} {ψ : Vec d L}
    {Z : Potential d L} {Y : RotationAt d L} {k : ℕ}

def topSize (U : ℝ) := rhoStarConst d * G.scale U G.k ^ d.toNat

def gridSum (ψ : Vec d L) (P : ℝ → Prop) :=
  ∑ z ∈ G.centers G.k, test (d := d) (pureOp ψ) P (G.sideAt G.k) z

def rotationError (U C : ℝ) (z : V d L) :=
  C/U * (16/G.q) * (variationSet (d := d) (G.χsq G.k z)).card

def gridError (Y : RotationAt d L) (ψ : Vec d L) (U C r : ℝ) :=
  ∑ z ∈ G.centers G.k, loss ψ (Y ψ) (missing (d := d) (cube (G.sideAt G.k) z))
    (signedCount (d := d) (G.χsq G.k z)) (fun X => n G X G.k z) r
      (rotationError G U C z)

lemma square_range (hg : Prescribed G) {z : V d L} (hz : z ∈ G.centers G.k) (x : V d L) :
    G.χsq G.k z x ∈ Set.Icc (0:ℝ) 1 := by
  rw [profile_eq G hg le_rfl hz]
  obtain ⟨hp,hl⟩ := blockCutoff_mem_Icc (dvd_mul_left G.q (G.mult G.k)) G.fits z x
  exact ⟨sq_nonneg _,pow_le_one₀ hp hl⟩

lemma square_gradient (hg : Prescribed G) {z : V d L} (hz : z ∈ G.centers G.k)
    (x y : V d L) (hxy : (torusGraph d.toNat L).Adj x y) :
    |G.χsq G.k z x - G.χsq G.k z y| ≤ 16/(G.q:ℝ) := by
  have hd : G.q ∣ G.sideAt G.k := dvd_mul_left _ _
  have hx := blockCutoff_mem_Icc hd G.fits z x
  have hy := blockCutoff_mem_Icc hd G.fits z y
  have h := blockCutoff_regular hd G.fits z x y hxy
  rw [profile_eq G hg le_rfl hz,profile_eq G hg le_rfl hz, sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg hx.1 hy.1)]
  refine (mul_le_mul (show _ ≤ (2:ℝ) from (add_le_add hx.2 hy.2).trans (by norm_num))
    h (abs_nonneg _) (by norm_num)).trans_eq ?_
  ring

theorem grid_transfer (hy : Realization (d := d) Y Z U C k) (hg : Prescribed G)
    (hn : ‖ψ‖ = 1) (hr : 0 < r) (he : 4*r ≤ ε * topSize G U)
    (ht : (1-ν)*topSize G U < richSize G U b - 3*r) (hl : 4*r ≤ richSize G U b - 3*r) :
    let H := richSize G U b
    let e := gridError G Y ψ U C r
    gridSum G ψ (bad ν ε (topSize G U)) ≤ markEvents G (Y ψ) r - markEvents G (Y ψ) H + 3*e ∧
    markEvents G (Y ψ) H ≤ gridSum G ψ (rich ν (topSize G U)) + e := by
  have hz (z) (hm : z ∈ G.centers G.k) := by
    have hd : 0 ≤ 16/(G.q:ℝ) := by positivity
    have ha := square_range G hg hm
    have hb := square_gradient G hg hm
    have hδ : 0 ≤ rotationError G U C z :=
      (onorm_nonneg (d := d) _).trans (hy.2.2.2.2 _ _ hd ha hb)
    exact cube_transfer Y ψ hn (G.sideAt G.k) z (signedCount (d := d) (G.χsq G.k z))
      (fun X => n G X G.k z) (fun X => n_nonnegative G X _ _) hr he ht hl hδ
      (signed_commutator hy hd ha hb)
  constructor
  · simpa only [gridSum,markEvents,gridError,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum] using Finset.sum_le_sum (fun z hm => (hz z hm).1)
  · simpa only [gridSum,markEvents,gridError,Finset.sum_add_distrib] using
      Finset.sum_le_sum (fun z hm => (hz z hm).2)

theorem grid_probabilities (hy : Realization (d := d) Y Z U C k) (hg : Prescribed G)
    (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hw : 1 ≤ G.scale U 0)
    (hw' : G.scale U 0 ≤ w) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hr : 0 < r) (he : 4*r ≤ ε * topSize G U)
    (ht : (1-ν)*topSize G U < richSize G U b - 3*r) (hl : 4*r ≤ richSize G U b - 3*r) :
    let K := thinConstant d w * G.scale U G.k ^ d.toNat
    let e := gridError G Y ψ U C r
    let a := topSize G U
    let p := K * leafMean G U b c₅ (Y ψ)
    gridSum G ψ (bad ν ε a) ≤ p / r + 3*e ∧
    (h:ℝ)/(3*a) ≤ gridSum G ψ (rich ν a) + p / (3*a) + e := by
  have hsec : Y ψ ∈ sectorH d L h := (hy.2.2.1 _ _).mpr hψ
  obtain ⟨hp,hq⟩ := block_law G (c₅ := c₅) hu hb hw hw' hh hsec ((Y.norm_map ψ).trans hn) hr
  obtain ⟨hv,ht'⟩ := grid_transfer G hy hg hn hr he ht hl
  have ha : 0 < 3*topSize G U := mul_pos (by norm_num) (mul_pos
    (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu _) _))
  constructor
  · exact hv.trans (add_le_add ((le_div_iff₀' hr).mpr hp) le_rfl)
  · rw [add_right_comm,← sub_le_iff_le_add,← sub_div,div_le_iff₀' ha]
    have h := mul_le_mul_of_nonneg_left ht' ha.le
    unfold topSize at h ⊢
    linarith only [hq,h]

end FromZero
