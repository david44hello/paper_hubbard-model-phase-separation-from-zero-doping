-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ActiveLayer
public import FromZero.NearCorners
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf ExactHubbard.Coherent WeakExchange.Absorb
variable {n k : ℕ} {R : Recorded d L n} {gauge : TJConf (V d L) → ℝ}
    {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c τ : ℝ}
    {a : V d L} {C₂ m δ : ℝ}

lemma no_heat (hR : (filled A f).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) (hB : B ⊆ A) :
    kinetic d B (family R gauge) = 0 := by
  rw [← kinetic_register]
  exact Finset.sum_eq_zero fun i _ =>
    (empty_internal (d := d) (F := R.waves gauge i) (B := B)
      (fun x hx => register_zero hR hg (filled_empty f (hB hx)) i)).1

lemma hot_near (hu : 0 < U) (h₂ : 0 < C₂)
    (hR : (filled (voidSide G t u) f).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) (r : ℕ) :
    Heat.hotCubesAt d L G.q G.M (polaronR d U) C₂ (phase G t) (family R gauge) r ⊆
      thick G (contour G t) (max (r-8) 13) := by
  intro a ha
  obtain ⟨ha,hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨hc,_,hcst⟩ := Finset.mem_filter.mp ha
  rw [← base_corners] at hc
  have trivial_case (h : a ∈ contour G t) : a ∈ thick G (contour G t) (max (r-8) 13) :=
    Finset.mem_filter.mpr ⟨hc,a,h,by simp⟩
  rcases in_some_class G t hc with h|h|h|h
  · exact full_step h ((within_iff t _ hc).mp (withinDist_mono (le_max_left _ _) hd))
  · exact trivial_case (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  · exact trivial_case (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  by_cases hn : a ∈ thick G (contour G t) 13
  · obtain ⟨_,z,hz,haz⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hc,z,hz,haz.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  have he := no_heat hR hg (void_five h hn u)
  rw [Heat.fiveEnergy,he,mul_zero,register_unit R hg] at hcst
  have hs := HubbardSurface.polaronR_pos d hu
  have hq := G.grid.positive
  exact ((not_lt_of_ge hcst) (by positivity)).elim

lemma hot_zone_near (hu : 0 < U) (h₂ : 0 < C₂)
    (hR : (filled (voidSide G t u) f).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) :
    Heat.hotZone d L G.q G.M (polaronR d U) C₂ (phase G t) (family R gauge) r ⊆
      nearCubes G t := by
  intro z hz
  obtain ⟨a,ha,hza⟩ := Finset.mem_biUnion.mp hz
  have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  have hzc := neighborhood_subset_corners G.grid.divides hc hza
  have hd := (mem_neighborhood_iff G.grid.positive G.grid.divides hc hzc).mp hza
  rw [← base_corners] at hzc
  exact near_step hzc (hot_near hu h₂ hR hg r ha) hd (by omega)

def changesAt (G : Layout d L) (t : G.Record) (r : ℕ) (U C₂ : ℝ)
    {ι : Type} [Fintype ι] (Y : Heat.Family ι d L) :=
  boundaryCubes G t r ∪ surfaceCubes d G.q (voidCore G t) ∪
    Heat.hotZone d L G.q G.M (polaronR d U) C₂ (phase G t) Y r

theorem changes_near (hu : 0 < U) (h₂ : 0 < C₂)
    (hR : (filled (voidSide G t u) f).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) :
    changesAt G t r U C₂ (family R gauge) ⊆ nearCubes G t :=
  Finset.union_subset (Finset.union_subset (boundary_near hr hm t) (surface_near (by omega) t))
    (hot_zone_near hu h₂ hR hg hr hm)

end FromZero.Patch
