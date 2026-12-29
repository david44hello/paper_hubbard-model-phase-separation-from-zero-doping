-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReferenceLimit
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

open CellSurface
variable {D₀ : Setup} {η : ℝ}

lemma ref_selection (hz : Applies D₀ U Z) (hu : 0 < U) (hη : 0 < η)
    (hf : HasReference D₀ Z U η) (A : SetOfSites d L) (r : ℕ) :
    ∃ s : V d L, ∃ g : Ensemble d L,
      energy Z U (mZero d U) g (shiftRegion A (offset d s))ᶜ +
      defectFee U g (Leaf.strip (shiftRegion A (offset d s)) r) ≤
      η * volume d U L + referenceRate d D₀ * regionVol (d := d) U (Leaf.strip A r) := by
  obtain ⟨f,h₁,h₂⟩ := hf
  let g := fun s : V d L => translated (s-offset d s) f
  let v := fun s : V d L =>
    energy Z U (mZero d U) (g s) (shiftRegion Aᶜ (offset d s)) +
    defectFee U (g s) (Leaf.strip (shiftRegion A (offset d s)) r)
  let z := η * volume d U L + referenceRate d D₀ * regionVol (d := d) U (Leaf.strip A r)
  have hcard : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  have hv : ∑ s, v s ≤ (Fintype.card (V d L):ℝ) * z := by
    unfold v g z
    rw [Finset.sum_add_distrib,ref_energy hz.2.2.1,ref_cost,mul_add]
    have hp := volume_pos d L hu
    refine add_le_add ((mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity))) ?_
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans_eq ?_
    rw [hcard,volume,regionVol]
    ring
  obtain ⟨s,hs⟩ := small_sample v hv
  refine ⟨s,g s,?_⟩
  rw [← shiftRegion_compl]
  exact hs

theorem one_shift (hz : Applies D₀ U Z) (hη : 0 < η)
    (hf : HasReference D₀ Z U η) (hfloor : Floor Z U η)
    (A : SetOfSites d L) (f : Ensemble d L) :
    ∃ s : V d L, let B := shiftRegion A (offset d s);
      -(2*η * volume d U L) ≤ energy Z U (mZero d U) f B +
        4 * surfaceRate d D₀.C₀ * regionVol (d := d) U (Leaf.strip A D₀.s₀) +
        defectFee U f (Leaf.strip B (D₀.s₀+1)) +
        referenceRate d D₀ * regionVol (d := d) U (Leaf.strip A (D₀.s₀+1)) := by
  have hu : 0 < U := by linarith only [D₀.hu,hz.1]
  have hL : 2 ≤ L := (by decide : 2 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos _) hz.2.1)
  obtain ⟨s,g,hs⟩ := ref_selection hz hu hη hf A (D₀.s₀+1)
  let B := shiftRegion A (offset d s)
  have h := splice_price hz.2.2.1 hu D₀.hc ((div_le_one hu).mpr hz.1) D₀.hs hL hfloor B f g
  have he : regionVol (d := d) U (Leaf.strip B D₀.s₀) =
      regionVol (d := d) U (Leaf.strip A D₀.s₀) := by
    rw [regionVol,regionVol,show (Leaf.strip B D₀.s₀).card =
      (Leaf.strip A D₀.s₀).card from Leaf.strip_card _ _ _]
  rw [he] at h
  refine ⟨s,?_⟩
  unfold B at h
  dsimp only
  linarith only [h,hs]

end FromZero.Patch
