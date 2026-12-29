-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadAmounts
public import FromZero.SeedMultiplier
public import FromZero.FineCount
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}
variable {t : G.Record} {i : ℕ} {δ a : ℝ}

private lemma sum_const_le_of_mem {ι : Type} {D E : Finset ι}
    {v : ℝ} {f : ι → ℝ}
    (hf : ∀ y ∈ E, 0 ≤ f y)
    (h : ∀ y ∈ D, y ∈ E ∧ v ≤ f y) :
    (∑ _y ∈ D, v) ≤ ∑ y ∈ E, f y := by
  have hsub : D ⊆ E := fun y hy => (h y hy).1
  calc
    _ ≤ ∑ y ∈ D, f y := Finset.sum_le_sum fun y hy => (h y hy).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => hf y hy

/-- Proposition 5.3. Sum the local contour bound over the charged
nonfull blocks at a fixed level. -/
theorem surface_first (hu : 0 < U)
    (hc : ∀ i ≤ G.k, ∀ a ∈ G.centers i, nonfull G t i a → 1/2 ≤ u G U X i a →
      K * Layout.gap b i * G.scale U i ^ (d.toNat-1) ≤
      G.scale U 0 ^ (d.toNat-1) * pay G U t X (G.baseSet i a))
    (hp : ∀ i ≤ G.k, ∑ y ∈ G.centers i, pay G U t X (G.baseSet i y) ≤ Labels.P G U t X) :
    ∀ i ≤ G.k, K * Layout.gap b i * G.scale U i ^ (d.toNat-1) * nonfullCount G U t X i ≤
      surfaceCost G U t X := by
  intro i hi
  have h₀ : 0 ≤ G.scale U 0 ^ (d.toNat-1) :=
    pow_nonneg (unit_volume_pos G hu 0).le _
  calc
    _ = ∑ _y ∈ (charged G U t X i).filter (fun y => G.tag t i y ≠ .full),
        K * Layout.gap b i * G.scale U i ^ (d.toNat-1) := by
      rw [nonfullCount,Finset.sum_const,nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∑ y ∈ G.centers i,
        G.scale U 0 ^ (d.toNat-1) * pay G U t X (G.baseSet i y) := by
      refine sum_const_le_of_mem ?_ ?_
      · exact fun y _ => mul_nonneg h₀ (pay_nonnegative G hu t X _)
      · intro y hy
        obtain ⟨hy,hf⟩ := Finset.mem_filter.mp hy
        obtain ⟨hy,hn,hm⟩ := Finset.mem_filter.mp hy
        exact ⟨hy,hc i hi y hy ⟨hn,hf⟩ hm⟩
    _ ≤ surfaceCost G U t X := by
      rw [← Finset.mul_sum,surfaceCost]
      exact mul_le_mul_of_nonneg_left (hp i hi) h₀

/-- The volumes of all level-i children of a parent sum to its volume. -/
lemma child_volume_sum (U : ℝ) (hi : i+1 ≤ G.k) {z : V d L}
    (hz : z ∈ G.centers (i+1)) :
    ∑ _y ∈ (G.centers i).filter (fun y => y ∈ cube (G.sideAt (i+1)) z),
      G.scale U i ^ d.toNat = G.scale U (i+1) ^ d.toNat := by
  have hd := side_dvd G (Nat.le_succ i)
  rw [Finset.sum_const,nsmul_eq_mul,Layout.centers,
    card_subcorners hd (level_dvd G hi) hz,Nat.cast_pow,← mul_pow,
    Layout.scale,Layout.scale,← mul_div_assoc,← Nat.cast_mul,Nat.div_mul_cancel hd]

/-- Proposition 5.3. Group the charged blocks by their parents.
Each charged child witnesses expansion and the density threshold
for its parent, so the triple payment covers its share of the volume. -/
theorem surface_second (hu : 0 < U)
    (hc : ∀ i ≤ G.k, ∀ a ∈ G.centers i, G.expanded t i a →
      (∃ y ∈ G.centers (i-1), y ∈ cube (G.sideAt i) a ∧ 1/2 ≤ u G U X (i-1) y) →
      1 ≤ pay G U t X (G.triple i a))
    (hp : ∀ i ≤ G.k, ∑ y ∈ G.centers i, pay G U t X (G.triple i y) ≤
      3^d.toNat * Labels.P G U t X) :
    ∀ i < G.k, (charged G U t X i).card * G.scale U i ^ d.toNat ≤
      3^d.toNat * G.scale U (i+1) ^ d.toNat * Labels.P G U t X := by
  intro i hi
  have hi' : i+1 ≤ G.k := hi
  let g := fun y : V d L => Whitney.cornerOf (G.sideAt (i+1)) y
  have hg : ∀ y ∈ charged G U t X i, g y ∈ G.centers (i+1) :=
    fun y _ => Whitney.cornerOf_mem_corners y
  have hv : 0 ≤ G.scale U i ^ d.toNat :=
    pow_nonneg (unit_volume_pos G hu i).le _
  have hv' : 0 ≤ G.scale U (i+1) ^ d.toNat :=
    pow_nonneg (unit_volume_pos G hu (i+1)).le _
  calc
    _ = ∑ _y ∈ charged G U t X i, G.scale U i ^ d.toNat := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ G.scale U (i+1) ^ d.toNat *
        ∑ z ∈ G.centers (i+1), pay G U t X (G.triple (i+1) z) := by
      rw [← Finset.sum_fiberwise_of_maps_to hg,Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← child_volume_sum U hi' hz,Finset.sum_mul]
      refine sum_const_le_of_mem ?_ ?_
      · exact fun _ _ => mul_nonneg hv (pay_nonnegative G hu t X _)
      · intro y hy
        obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
        obtain ⟨hy,hn,hm⟩ := Finset.mem_filter.mp hy
        have hcube : y ∈ cube (G.sideAt (i+1)) z := by
          rw [← he]
          exact Whitney.mem_cube_cornerOf (side_pos G (i+1)) y
        have hex : G.expanded t (i+1) z :=
          ⟨Nat.succ_pos i,y,hy,hcube,hn⟩
        have hpay := hc (i+1) hi' z hz hex ⟨y,hy,hcube,hm⟩
        exact ⟨Finset.mem_filter.mpr ⟨hy,hcube⟩,
          le_mul_of_one_le_right hv hpay⟩
    _ ≤ G.scale U (i+1) ^ d.toNat * (3^d.toNat * Labels.P G U t X) :=
      mul_le_mul_of_nonneg_left (hp (i+1) hi') hv'
    _ = _ := by ring

end FromZero.Record
