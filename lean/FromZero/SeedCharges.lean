-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedAllowance
public import FromZero.WeightedKernel
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    {X : Config (V d L)} {π : Pairs (V d L)} {M : ℝ}

def growth (x z : V d L) := (1+distance (d := d) x z)^(2*d.toNat+2)

def singleCost (s : Seeds (V d L)) (z x : V d L) :=
  growth (d := d) x z * (s.single x + s.base x)

def pairCost (s : Seeds (V d L)) (z : V d L) (p : V d L × V d L) :=
  min (growth (d := d) p.1 z) (growth (d := d) p.2 z) * s.pair p.1 p.2

def projectedCost (s : Seeds (V d L)) (X : Config (V d L)) (z : V d L)
    (π : Pairs (V d L)) :=
  seedAllowance X π (s.base z) (singleCost (d := d) s z) (pairCost (d := d) s z)
    (fun u => penalty (law (d := d) s) u z X π)

lemma growth_pos (x z : V d L) : 0 < growth (d := d) x z :=
  pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (distance_nonneg _ _)) _

lemma singleCost_nonneg (hs : s.bounded) (z x : V d L) :
    0 ≤ singleCost (d := d) s z x :=
  mul_nonneg (growth_pos _ _).le (add_nonneg (hs.1 x).1 (hs.2 x x).1)

lemma pairCost_nonneg (hs : s.bounded) (z : V d L) (p : V d L × V d L) :
    0 ≤ pairCost (d := d) s z p :=
  mul_nonneg (le_min (growth_pos _ _).le (growth_pos _ _).le) (hs.2 _ _).1

def GrowthBound (s : Seeds (V d L)) (M : ℝ) :=
  ∀ x, (∑ z, (law (d := d) s).w x z * growth (d := d) x z) ≤ M

lemma sum_mark_cost (hs : s.bounded) (hm : GrowthBound (d := d) s M)
    {x : V d L} (hx : x ∈ marks X π) :
    (∑ z, singleCost (d := d) s z x * penalty (law (d := d) s) (false,x) z X π) ≤
      M * (s.single x + s.base x) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hm x)
    (add_nonneg (hs.1 x).1 (show 0 ≤ s.base x from (hs.2 x x).1)))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [penalty_mark _ _ hx,singleCost]
  ring

lemma sum_pair_cost (hs : s.bounded) (hm : GrowthBound (d := d) s M)
    (hπ : Valid X π) {v : V d L × V d L} (hv : v ∈ π) :
    let W := law (d := d) s
    (∑ z, pairCost (d := d) s z v *
      (penalty W (false,v.1) z X π + penalty W (true,v.2) z X π)) ≤
      4*M * s.pair v.1 v.2 := by
  rcases v with ⟨x,y⟩
  let W := law (d := d) s
  have hw (v z : V d L) : 0 ≤ W.w v z := (kernel_pos distance_nonneg v z).le
  have hxy := (hs.2 x y).1
  have hsum := mul_le_mul_of_nonneg_right (add_le_add (hm x) (hm y))
    (show 0 ≤ 2 * s.pair x y from by positivity)
  refine le_trans ?_ (hsum.trans_eq (by ring))
  rw [← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  dsimp only
  rw [penalty_hole W z hπ hv,penalty_double W z hπ hv]
  have he : W.w z y = W.w y z :=
    kernel_symm (n := d.toNat) (dist := distance (d := d)) distance_comm z y
  rw [he]
  let G := growth (d := d) (L := L)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (G x z) (G y z)) (hw x z)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (G x z) (G y z)) (hw y z)
  change min (G x z) (G y z) * s.pair x y *
    (W.w y z + W.w x z + (W.w y z + W.w x z)) ≤
    (W.w x z * G x z + W.w y z * G y z) * (2 * s.pair x y)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (by positivity))
  ring

end FromZero.Match
