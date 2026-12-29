-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.InBlocks
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- On the chosen grid the hierarchical definition of χ² is exactly the
square of the product cutoff, including at the faces of neighboring cells. -/
theorem profile_eq {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    (hg : Prescribed G) {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i)
    (x : V d L) :
    G.χsq i a x = blockCutoff d L G.q (G.sideAt i) a x ^ 2 := by
  rw [Layout.χsq, block_membership G hi ha, hg.1]
  exact (blockCutoff_sq_eq_sum hg.2.1 (dvd_mul_left _ _) (level_dvd G hi) ha x).symm

theorem profile_relative {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    (hg : Prescribed G) {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i)
    {x y : V d L} (hxy : (torusGraph d.toNat L).Adj x y)
    (hx : x ∉ faceLayer d L G.q (G.sideAt i) a) :
    G.χsq i a y ≤ 4 * G.χsq i a x := by
  have hqb : G.q ∣ G.sideAt i := dvd_mul_left _ _
  rw [profile_eq G hg hi ha,profile_eq G hg hi ha]
  have h := blockCutoff_rel hqb (level_dvd G hi) a x y hxy hx
  have h0 := (blockCutoff_mem_Icc hqb (level_dvd G hi) a y).1
  exact (pow_le_pow_left₀ h0 h 2).trans_eq (by ring)

namespace ProductGrid
def PriceLaw (d : Dim) : Prop :=
  ∀ D : Setup, ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Set.Ioc (0:ℝ) (1/8),
    ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop, ∃ Cs : ℝ, 0 < Cs ∧
      ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L,
      Applies D U Z → ∀ G : Layout d L, Prescribed G → G.growth U →
      G.scale U 0 ∈ Set.Icc S (S+1) → NodeBound Z G U (D.C/U) b c₅ C Cs


def Chain (d : Dim) (D : Setup) (a : Rate) (limit : ℝ → ℝ) : Prop :=
  (∀ c₄ : ℝ, 0 < c₄ → limit c₄ ∈ Set.Ioc (0:ℝ) 1) ∧
  ∀ b ∈ Set.Ioo (0:ℝ) (1/8), ∀ M : ℕ, 20 ≤ M → ∀ c₄ : ℝ, 0 < c₄ →
    ∀ c₅ ∈ Set.Ioc (0:ℝ) (limit c₄), ∀ᶠ S : ℝ in atTop,
      UniformFast S (a b c₅) ∧
      ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
        ∀ G : Layout d L, rangeOf G M G.k U S → Prescribed G →
          ChainBound G Z U (D.C/U) b c₄ c₅ (errorAt a G U b c₅)

def Leaf (d : Dim) (D : Setup) (a : Rate) (limit : ℝ → ℝ) (b₀ c c₆ : ℝ) : Prop :=
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c₅ ∈ Set.Ioc (0:ℝ) (limit c₄),
    ∀ᶠ S : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
      ∀ m : ℝ, supportAt d U b m → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
        ∀ G : Layout d L, rangeOf G M k U S → Prescribed G →
          LeafBound G Z U b c₅ m c c₆ C (errorAt a G U b c₅) η

def ChainLaw (d : Dim) := ∀ D : Setup, ∃ a limit, Chain d D a limit

def LeafLaw (d : Dim) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∃ c c₆ : ℝ, 0 < c ∧ 0 < c₆ ∧
    ∀ D : Setup, ∃ a limit, Chain d D a limit ∧ Leaf d D a limit b₀ c c₆

def SmallCost (d : Dim) (D : Setup) (a : Rate) (b c₅ S U C : ℝ) (M : ℕ) :=
  ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D U Z →
    ∀ G : Layout d L, rangeOf G M k U S → Prescribed G → noContour G U b c₅ ∧
      ∀ h ≤ torusSites d L, (h:ℝ) ≤ upper d b * volume d U L →
      ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 → |grandCost Z U h ψ| ≤ δ * volume d U L →
        leafMean G U b c₅ ψ ≤ C * errorAt a G U b c₅ * h + η * volume d U L

def SmallLaw (d : Dim) :=
  ∃ b₀ ∈ Set.Ioo (0:ℝ) (1/8), ∀ D : Setup, ∃ a limit, Chain d D a limit ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ cmax : ℝ, 0 < cmax ∧
    ∀ c₄ ∈ Set.Ioc (0:ℝ) cmax, ∀ c₅ ∈ Set.Ioc (0:ℝ) (limit c₄),
    ∀ᶠ S : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ U : ℝ in atTop, SmallCost d D a b c₅ S U C M


theorem specialize_chain {d : Dim} {D : Setup} {a : Rate} {lim : ℝ → ℝ}
    (hc : FromZero.Chain d D a lim) : Chain d D a lim := by
  refine ⟨hc.1,fun b hb M hM t ht z hz => ?_⟩
  filter_upwards [hc.2 b hb M hM t ht z hz] with S hs
  refine ⟨hs.1,?_⟩
  filter_upwards [hs.2] with U hu
  exact fun L inst Z hZ G hG _ => hu L Z hZ G hG

theorem specialize_leaf {d : Dim} {D : Setup} {a : Rate} {lim : ℝ → ℝ} {b₀ c c₆ : ℝ}
    (hl : FromZero.Leaf d D a lim b₀ c c₆) : Leaf d D a lim b₀ c c₆ := by
  intro b hb
  obtain ⟨M,hM,r,hr,h⟩ := hl b hb
  refine ⟨M,hM,r,hr,fun t ht z hz => ?_⟩
  filter_upwards [h t ht z hz] with S hs
  obtain ⟨C,hC,hs⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hs] with U hu
  intro m hm k η he
  filter_upwards [hu m hm k η he] with L hL
  intro inst Z hZ G hG _
  exact hL Z hZ G hG

theorem specialize {d : Dim} (hl : FromZero.LeafLaw d) : LeafLaw d := by
  obtain ⟨b,hb,c,z,hc,hz,h⟩ := hl
  refine ⟨b,hb,c,z,hc,hz,fun D => ?_⟩
  obtain ⟨a,t,ha,ht⟩ := h D
  exact ⟨a,t,specialize_chain ha,specialize_leaf ht⟩

end ProductGrid

end FromZero
