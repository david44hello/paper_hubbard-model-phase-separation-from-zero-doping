-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CountControl
public import FromZero.GeometricPart
public import FromZero.CompatiblePair
public import FromZero.ReadPrice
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
    {X Y : Occupation d L} {M K : ℝ}

open Match

def blockLaw (G : Layout d L) (j : ℕ) (x : V d L) :=
  singlesAt (d := d) (fun y => profile G j x y / 4)

def blockPaths (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  pathCost (bare (d := d)) (defects (d := d) X) (profile G j x)

def blockCountAt (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  count (bare (d := d)) (defects (d := d) X) (profile G j x)

def gradAt (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  gradFee r G j x (markProb (bare (d := d)) (defects (d := d) X))

def pathAt (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  activityAt (blockLaw G j x) (defects (d := d) X)

def insertAt (r : ℕ) (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L) :=
  addedAt (blockLaw G j x) (distance (d := d)) r (defects (d := d) X)

def profileControl (r : ℕ) (M K : ℝ) (G : Layout d L) :=
  ∀ j x, CountControl (d := d) (blockLaw G j x) r M ∧
    ∀ X, allowed (defects (d := d) X) →
      ∑ y, insertAt r G j x X y ≤ K * (blockPaths G j x X + blockCountAt G j x X)

lemma block_bounded (G : Layout d L) (j : ℕ) (x : V d L) :
    (blockLaw G j x).seed.bounded := by
  apply singles_bounded
  intro y
  have h : profile G j x y ∈ Set.Icc (0:ℝ) 1 := decay_mem_Icc G _ _ _
  change profile G j x y / 4 ∈ Set.Icc (0:ℝ) (1/2)
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

lemma block_pos (G : Layout d L) (j : ℕ) (x : V d L) :
    ∀ y z, 0 < (blockLaw G j x).w y z :=
  kernel_w (d := d) _

lemma block_path_quarter (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L) :
    let W := blockLaw G j x
    pathCost W (defects (d := d) X) W.seed.single = (1/4:ℝ) * blockPaths G j x X := by
  intro W
  have he : W.seed.single = fun y => (1/4:ℝ) * profile G j x y := by
    funext y
    change profile G j x y / 4 = _
    ring
  rw [he,pathCost_mul,blockPaths]
  exact congrArg ((1/4:ℝ) * ·) (cost_eq_bare _ _ _)

lemma block_count_quarter (G : Layout d L) (j : ℕ) (x : V d L) (X : Occupation d L) :
    let W := blockLaw G j x
    count W (defects (d := d) X) W.seed.single = (1/4:ℝ) * blockCountAt G j x X := by
  intro W
  have he : W.seed.single = fun y => (1/4:ℝ) * profile G j x y := by
    funext y
    change profile G j x y / 4 = _
    ring
  rw [he,count_mul,blockCountAt]
  exact congrArg ((1/4:ℝ) * ·) (count_eq_bare _ _ _)

lemma pathAt_sum (G : Layout d L) (j : ℕ) (x : V d L) (ha : allowed (defects (d := d) X)) :
    ∑ y, pathAt G j x X y ≤ 3 * ((1/4:ℝ) * blockPaths G j x X) := by
  rw [← block_path_quarter]
  exact activity_total (block_pos G j x) (block_bounded G j x) ha (fun _ _ => rfl)

lemma block_nonnegative (G : Layout d L) (j : ℕ) (x : V d L)
    (ha : allowed (defects (d := d) X)) (r : ℕ) (y : V d L) :
    0 ≤ gradAt r G j x X y ∧ 0 ≤ pathAt G j x X y ∧ 0 ≤ insertAt r G j x X y := by
  have hw := block_pos G j x
  have hs := block_bounded G j x
  refine ⟨?_,activity_nonneg hw hs ha y,addedAt_nonneg hw hs ha _ r y⟩
  have hg : 0 ≤ G.χsq j x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp := markProb_nonnegative (kernel_w (d := d) _) (bare_good d L r).1
    (defects (d := d) X) y
  unfold gradAt gradFee
  dsimp only
  exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg hg hp))
    (mul_nonneg (by positivity) (ind_nonnegative _))

theorem profile_control (d : Dim) (r : ℕ) (hr : 3 ≤ r) :
    ∃ C M K : ℝ, 1 ≤ C ∧ 0 < M ∧ 0 < K ∧ ∀ L : ℕ, ∀ [NeZero L],
      ∀ G : Layout d L, C ≤ (G.q:ℝ) → profileControl r M K G := by
  obtain ⟨C,hC,hd⟩ := decay_regular d r
  have hc := zero_lt_one.trans_le hC
  obtain ⟨M,hm,h₁⟩ := uniform_control d r hr hc
  obtain ⟨J,hj,h₂⟩ := insertion d r hr C hc
  obtain ⟨K,hk,h₃⟩ := local_law d r hr C hc
  refine ⟨C,M,(J + 3*K^2*J)/4,hC,hm,by positivity,?_⟩
  intro L inst G hq j x
  have hs := hd L G hq (G.support j x) (2*d.toNat+2) le_rfl
  refine ⟨h₁ L _ _ hs,?_⟩
  intro X ha
  have hh := addedAt_total (block_pos G j x) hs.1 ha (fun _ _ => rfl)
    hj hk (h₃ L _ _ hs) (h₂ L _ _ hs _ ha)
  rw [block_path_quarter,block_count_quarter] at hh
  exact hh.trans_eq (by ring)

end FromZero.Record
