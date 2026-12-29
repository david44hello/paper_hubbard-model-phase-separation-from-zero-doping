-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PriceBounds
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

open Labels Leaf ExactHubbard.Coherent WeakExchange.Flex WeakExchange.Absorb
variable {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c : ℝ}

variable {S : SpinTable d L}
    {hn : ‖ψ‖ = 1} {a : V d L}

open PriceBounds
variable {k : ℕ} {i : Fin S.n} {y₀ T : ℝ}

lemma mixed_reach (ha : a ∈ mixed G t) : inReach G t a := by
  obtain ⟨hc,hm⟩ := (in_cells G (s := t) (fun m => m = .thin ∨ m = .high) _).mp ha
  refine ⟨hc,a,hc,?_,by simp⟩
  intro h
  have hv := ((in_cells G (s := t) (· = .negative) _).mp h).2
  simp [hv] at hm

lemma occupied_reach (ha : a ∈ occupied G t) : inReach G t a := by
  obtain ⟨hc,hm⟩ := (in_cells G (s := t) (· = .low) _).mp ha
  refine ⟨hc,a,hc,?_,by simp⟩
  intro h
  have hv := ((in_cells G (s := t) (· = .negative) _).mp h).2
  simp [hv] at hm

theorem mixed_price (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (ha : a ∈ mixed G t)
    (h : Condition.Matches (original (d := d) ψ hn) (vacanciesAfter (voidSide G t u)) S.ν (spinPost S))
    (hi : 0 < S.ν.weight i) (hy : y₀ ≤ cubeOcc (S.row i).raw G.grid (polaronR d U) a)
    (hT : 0 ≤ T) (hprice : ((b/9 ≤ y₀ ∧ y₀ ≤ 1-b/2) ∨ 2 ≤ y₀) → 1+y₀ ≤ T) :
    1 + markMean G U a (Condition.liftLaw h i) ≤ T + 432/b *
      (cubeOcc (S.row i).raw G.grid (polaronR d U) a - y₀ + extraMean G U a (Condition.liftLaw h i)) := by
  have hx := conditional_split h (mixed_reach ha) U i hi
  have he := extra_nn (G := G) hu h hk hψ a i
  obtain ⟨hc,hm⟩ := (in_cells G (s := t) (fun m => m = .thin ∨ m = .high) _).mp ha
  have hw := conditional_window hu hb hs hc h i
  refine le_trans (add_le_add le_rfl ((le_add_of_nonneg_right he).trans_eq hx.symm))
    (mixed_point ⟨hb.1,hb.2.le⟩ he hy hT ?_ hprice)
  rcases hm with hm | hm
  · rw [hm,inWindow] at hw
    exact .inl ⟨by linarith [hw.1],by linarith [hw.2]⟩
  rw [hm,inWindow] at hw
  exact .inr (by linarith)

theorem occupied_price (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (ha : a ∈ occupied G t)
    (h : Condition.Matches (original (d := d) ψ hn) (vacanciesAfter (voidSide G t u)) S.ν (spinPost S))
    (hi : 0 < S.ν.weight i) (hy : y₀ ≤ cubeOcc (S.row i).raw G.grid (polaronR d U) a)
    (hT : 0 ≤ T) (hprice : 1/64 ≤ (rhoStarConst d * G.scale U 0 ^ d.toNat)*y₀ →
      y₀ ≤ b/3 → 1 ≤ T) :
    1 ≤ T + (216/b + 64*(rhoStarConst d * G.scale U 0 ^ d.toNat)) *
      (cubeOcc (S.row i).raw G.grid (polaronR d U) a - y₀ + extraMean G U a (Condition.liftLaw h i)) := by
  have hx := conditional_split h (occupied_reach ha) U i hi
  have he := extra_nn (G := G) hu h hk hψ a i
  obtain ⟨hc,hm⟩ := (in_cells G (s := t) (· = .low) _).mp ha
  have hw := conditional_window hu hb hs hc h i
  rw [hm,inWindow] at hw
  have hN := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) d.toNat)
  exact occupied_point ⟨hb.1,hb.2.le⟩ he hy hT hN
    (hw.2.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right he).trans_eq hx.symm) hN.le))
    (hx.le.trans (add_le_add hw.1 le_rfl)) hprice

end FromZero.Patch
