-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ExpandedCost
public import FromZero.AreaMass
public import FromZero.ContourMass
public import FromZero.ChainAssembly
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}


lemma base_dense_mixed (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hX : amp G U b c t X ≠ 0) (hx : x ∈ G.centers 0)
    (hn : nonfull G t 0 x) (hv : 1/2 ≤ u G U X 0 x) : x ∈ mixed G t := by
  have htag := ((tag_legal G ht hn.1).2.2).resolve_left hn.2
  have hN : x ∈ N G t := (in_cells G (s := t) fine x).mpr ⟨hx,by simpa using htag⟩
  by_contra hm
  have h := few_small G hb hX (not_mixed_few G t hN hm)
  linarith only [hv,h]

theorem area_payment (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i)
    (hn : nonfull G t i x) (hv : 1/2 ≤ u G U X i x) :
    areaRate d * Layout.gap b i * G.scale U i ^ (d.toNat-1) ≤
      G.scale U 0 ^ (d.toNat-1) * pay G U t X (G.baseSet i x) := by
  have h : areaRate d * Layout.gap b i * (G.mult i:ℝ)^(d.toNat-1) ≤
      pay G U t X (G.baseSet i x) := by
    cases i with
    | zero =>
      have hm := base_dense_mixed G hb ht hX hx hn hv
      rw [G.base,Nat.cast_one,one_pow,mul_one]
      have hg := (mid_bound hb 0).2
      refine (mul_le_of_le_one_left hg.1.le (areaRate_le d)).trans ?_
      exact (hg.2.trans (by norm_num : (1/8:ℝ) ≤ 1)).trans
        (mixed_paid G hu (by simp [base_zero] : x ∈ G.baseSet 0 x) hm)
    | succ j =>
      have htag : G.tag t (j+1) x = .neither := by
        simpa using ((tag_legal G ht hn.1).2.2).resolve_left hn.2
      have he : G.expanded t (j+1) x :=
        by_contra fun h => hn.2 (internal_full G ht hi hx hn.1 h).1
      exact area_from_mass G hu hb hX hi hx htag hv (opened_mass G hu hb ht hX hi hx he)
  have hscale : G.scale U i = G.mult i * G.scale U 0 := by
    rw [Layout.scale,Layout.scale,Layout.sideAt,Layout.sideAt,G.base,one_mul,
      Nat.cast_mul,mul_div_assoc]
  rw [hscale,mul_pow,← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left h (pow_pos (unit_volume_pos G hu 0) _).le

open Record in
theorem contour_surface (d : Dim) : surfaceInput d (areaRate d) := by
  intro b hb c _
  filter_upwards with S
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U hu
  intro L inst G _ _ _ t ht X _ hX
  refine ⟨surface_first hu ?_ (fun _ hi => pay_base_sum hu hi t X),
    surface_second hu ?_ (fun _ hi => pay_triple_sum hu hi t X)⟩
  · exact fun _ hi _ hx hn hv => area_payment G hu hb ht hX hi hx hn hv
  exact fun _ hi _ hx he hv => expanded_price G hu hb ht hX hi hx he hv

end FromZero.Contours
