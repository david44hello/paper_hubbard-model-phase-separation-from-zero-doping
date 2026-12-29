-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HeatDefects
public import FromZero.DirectRegister
public import ExactHubbard.HeatGain
public import ExactHubbard.HeatShape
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

lemma filled_vacancies (A B : SetOfSites d L) (f : Ensemble d L) :
    (filled A f).avg (localVacancies B) ≤ f.avg (localVacancies B) := by
  rw [localVacancies,avg_sum,avg_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [filled_empty f hx]
    exact Join.avg_empty _ _
  exact (filled_same A f _ (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hx))
    _ (empty_local x)).le

lemma register_cap (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (hn : ‖ψ‖ = 1)
    (hR : (filled A (pureState (d := d) ψ hn)).RecordedBy R)
    (hG : IsLocalGauge (torusGraph d.toNat L) gauge)
    (hr : 10 ≤ r) (hm : r+10 ≤ G.M) (ha : band G t r a) :
    occupation d (enlarged d L G.q a) (family R gauge) ≤
      3 * (6:ℝ)^d.toNat * rhoStarConst d * G.scale U 0 ^ d.toNat * nsq (family R gauge) +
        bandExtra G t ψ a := by
  rw [register_unit R hG,mul_one,← occupation_register]
  change (∑ i, occupation d (enlarged d L G.q a) (R.waves gauge i)) ≤ _
  rw [register_occupation hR hG]
  refine (filled_vacancies _ _ _).trans ?_
  rw [pure_avg]
  exact band_vacancies hu hg hb ht hk hψ hs hn hr hm ha

lemma hot_corners {ι : Type} [Fintype ι] (t : G.Record) (r : ℕ) (R C₂ : ℝ)
    (Y : Heat.Family ι d L) :
    Heat.hotZone d L G.q G.M R C₂ (phase G t) Y r ⊆ corners d L G.q := by
  intro x hx
  obtain ⟨Q,hQ,hxQ⟩ := Finset.mem_biUnion.mp hx
  exact neighborhood_subset_corners G.grid.divides
    (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 hxQ

lemma width_eq (G : Layout d L) (U : ℝ) :
    width d (exchangeJ U) G.q = G.scale U 0 := by
  rw [width,show 4 / exchangeJ U = U from exchange_of_inverse U]
  simp [Layout.scale,Layout.sideAt,G.base]

def hotPrice (G : Layout d L) (t : G.Record) (r : ℕ) (U C₂ : ℝ) {ι : Type} [Fintype ι]
    (Y : Heat.Family ι d L) :=
  1 / (2 * (5:ℝ)^d.toNat) *
    ∑ a ∈ Heat.hotCubesAt d L G.q G.M (polaronR d U) C₂ (phase G t) Y r,
      Heat.fiveEnergy d (polaronR d U) G.q Y a

end FromZero.Patch
