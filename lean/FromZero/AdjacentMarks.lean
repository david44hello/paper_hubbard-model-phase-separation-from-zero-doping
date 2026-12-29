-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PointPrices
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

lemma near_pair (ha : a ∈ Labels.F G t) (hx : x ∈ few G t)
    (hd : torusMaxDist a x ≤ G.q) :
    inReach G t x ∧ a ∈ Labels.F G t ∩ thick G (N G t) 1 := by
  have hc := (Finset.mem_sdiff.mp ha).1
  have hn : x ∈ N G t := by
    rcases Finset.mem_union.mp hx with ho|hv
    · obtain ⟨hx,he⟩ := (in_cells G (s := t) (· = .low) _).mp ho
      exact (in_cells G fine _).mpr ⟨hx,.inr (.inr (.inl he))⟩
    exact void_nonfull hv
  refine ⟨⟨((in_cells G fine x).mp hn).1,a,hc,fun h => (Finset.mem_sdiff.mp ha).2
    (void_nonfull h),?_⟩,Finset.mem_inter.mpr
      ⟨ha,Finset.mem_filter.mpr ⟨hc,x,hn,by rwa [one_mul]⟩⟩⟩
  rw [Whitney.torusMaxDist_comm]
  omega

theorem adjacent_price (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (ha : a ∈ Labels.F G t) (hx : x ∈ few G t)
    (hd : torusMaxDist a x ≤ G.q)
    (h : Condition.Matches (original (d := d) ψ hn) (vacanciesAfter (voidSide G t u)) S.ν (spinPost S))
    (hi : 0 < S.ν.weight i) (hy : y₀ ≤ cubeOcc (S.row i).raw G.grid (polaronR d U) a)
    {z : ℝ} (hz : z ≤ cubeOcc (S.row i).raw G.grid (polaronR d U) x)
    (hT : 0 ≤ T) (hprice : 1-2*b ≤ y₀ → z ≤ b/3 → 1 ≤ T) :
    1 ≤ T + 216/b *
      (cubeOcc (S.row i).raw G.grid (polaronR d U) a - y₀ + extraMean G U x (Condition.liftLaw h i)) := by
  obtain ⟨hr,hf⟩ := near_pair ha hx hd
  have he := extra_nn (G := G) hu h hk hψ x i
  have hE : a ∈ eligible G t := by
    rw [eligible_eq]
    obtain ⟨_,h₁⟩ := Finset.mem_inter.mp hf
    obtain ⟨hc,y,hy,hdy⟩ := Finset.mem_filter.mp h₁
    exact Finset.mem_inter.mpr ⟨ha,Finset.mem_filter.mpr ⟨hc,y,hy,
      hdy.trans (Nat.mul_le_mul_right _ (by have := hg.2.2.1; omega))⟩⟩
  have hfull := (full_measured hu hg hb ht hk hψ hs hE h i hi).1
  have hw := conditional_window hu hb hs hr.1 h i
  have hm : markMean G U x (Condition.liftLaw h i) ≤ b/4 := by
    rcases Finset.mem_union.mp hx with ho|hv
    · rw [((in_cells G (s := t) (· = .low) _).mp ho).2,inWindow] at hw
      exact hw.1
    rw [((in_cells G (s := t) (· = .negative) _).mp hv).2,inWindow] at hw
    exact hw.1
  exact neighbor_point ⟨hb.1,hb.2.le⟩ he hfull hy hT
    (hz.trans ((conditional_split h hr U i hi).le.trans (add_le_add hm le_rfl))) hprice

end FromZero.Patch
