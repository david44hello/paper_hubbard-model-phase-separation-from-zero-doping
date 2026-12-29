-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HeatBand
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


open WeakExchange.Absorb Whitney Clean HubbardCoexistence.Phys
variable {r : ℕ} {a : V d L} {T : SetOfSites d L} {ψ : Vec d L} {k : ℕ}

lemma bandExtra_sum (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hT : T ⊆ corners d L G.q) (t : G.Record) :
    (∑ a ∈ T, bandExtra G t ψ a) ≤
      (5:ℝ)^d.toNat * (4 * avg (d := d) ψ (selected (collar G t))) := by
  let p := fun x => avg (d := d) ψ (fun X => partnered d X x)
  have he (a : V d L) : bandExtra G t ψ a =
      ∑ x ∈ collar G t, if x ∈ Absorb.fiveCube d L G.q a then p x else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_comm]
    rfl
  have hp : (∑ x ∈ collar G t, p x) ≤ 4 * avg (d := d) ψ (selected (collar G t)) := by
    unfold p
    rw [← avg_sites,← avg_times]
    refine avg_mono_on fun X hx => ?_
    have ha := (charge_allowed hk (by_contra fun h => hx (hψ X h))).1
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (paired_price ha (collar G t))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 5^d.toNat))
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (avg_partner_nn hk hψ x)
  have hsub : T.filter (fun a => x ∈ Absorb.fiveCube d L G.q a) ⊆
      neighborhood d G.q 2 (foot G x) := by
    intro z hz
    obtain ⟨hz,hx⟩ := Finset.mem_filter.mp hz
    have hc := hT hz
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
    have hyc := neighborhood_subset_corners G.grid.divides hc hy
    have heq : foot G x = y := (Whitney.eq_cornerOf_of_mem_cube G.grid.divides hyc hxy).symm
    rw [heq]
    exact (mem_neighborhood_comm G.grid.positive G.grid.divides hc hyc).mp hy
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (by exact_mod_cast neighborhood_card (d := d) (q := G.q) (r := 2) (foot G x))

lemma sharp_split (A : SetOfSites d L) (X : Occupation d L) :
    ((A ∩ emptySites X).card:ℝ) = (∑ x ∈ A, realProb d X x) + ∑ x ∈ A, partnered d X x := by
  rw [partnered_total,Finset.inter_comm]
  ring

theorem band_vacancies (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (ha : band G t r a) :
    expect (localVacancies (d := d) (enlarged d L G.q a)) ψ ≤ richCap G U + bandExtra G t ψ a := by
  let A := enlarged d L G.q a
  let p (X : Occupation d L) := ((A ∩ emptySites X).card:ℝ)
  have hd (X : Occupation d L) : localVacancies (d := d) A ψ X = (p X:ℂ) * ψ X := by
    rw [localVacancies_apply]
    simp only [p,Complex.ofReal_natCast]
    rfl
  have he : expect (localVacancies (d := d) A) ψ = avg (d := d) ψ p := by
    rw [Pin.expect_diag hd]
    exact Finset.sum_congr rfl fun X _ => mul_comm _ _
  rw [he,bandExtra,← avg_sites,← avg_constant hn (richCap G U),← avg_plus]
  refine avg_mono_on fun X hx => ?_
  have hX : amp G U b c t X ≠ 0 := fun he => hx (hs X he)
  have hv := (charge_allowed hk (by_contra fun h => hx (hψ X h))).1
  unfold p
  rw [sharp_split]
  refine add_le_add (band_cap hu hg hb ht hX hr hm ha)
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => partnered_nn hv x))
  refine Finset.subset_inter ?_ (band_in hm ha hr)
  unfold A
  rw [enlarged_eq_nearCube_one G.grid.positive G.grid.divides ha.1]
  exact nearCube_mono (by decide : 1 ≤ 2) a

end FromZero.Leaf
