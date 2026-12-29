-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafTarget
public import FromZero.PairCut
public import FromZero.WeightedKernel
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

variable {I : SetOfSites d L}

/-- Euclidean torus distance to the set where pairs are selected.
For the empty set the probability of a pair seed is zero. -/
def separation (I : SetOfSites d L) (x : V d L) : ℝ :=
  if h : I.Nonempty then I.inf' h (distance (d := d) x) else 0

lemma nearest (h : I.Nonempty) (x : V d L) :
    ∃ z ∈ I, separation I x = distance (d := d) x z := by
  rw [separation,dite_eq_left h]
  exact Finset.exists_mem_eq_inf' h _

lemma separation_nn (I : SetOfSites d L) (x : V d L) :
    0 ≤ separation I x := by
  by_cases h : I.Nonempty
  · obtain ⟨z,_,hz⟩ := nearest h x
    rw [hz]
    exact distance_nonneg _ _
  simp [separation,h]

lemma separation_le {z : V d L} (hz : z ∈ I) (x : V d L) :
    separation I x ≤ distance (d := d) x z := by
  rw [separation,dite_eq_left (show I.Nonempty from ⟨z,hz⟩)]
  exact Finset.inf'_le _ hz

lemma separation_lip (I : SetOfSites d L) (x y : V d L) :
    separation I x ≤ separation I y + distance (d := d) x y := by
  by_cases h : I.Nonempty
  · obtain ⟨z,hz,he⟩ := nearest h y
    rw [he,add_comm]
    exact (separation_le hz x).trans (distance_triangle x y z)
  simpa only [separation,dite_eq_right h,zero_add] using distance_nonneg (d := d) x y

def surfaceSeeds (I : SetOfSites d L) (f : V d L → ℝ) : Seeds (V d L) where
  single := f
  pair := fun x y => if I.Nonempty then (pairCut d L (separation I x)).pair x y else 0

lemma diagonal_bound (I : SetOfSites d L) (f : V d L → ℝ) (x : V d L) :
    (surfaceSeeds I f).base x ≤
      ∑ z ∈ I, ((1 + distance (d := d) z x)^(d.toNat+1))⁻¹ := by
  have hn (z : V d L) (_ : z ∈ I) : 0 ≤ ((1 + distance (d := d) z x)^(d.toNat+1))⁻¹ := by
    have := distance_nonneg (d := d) z x
    positivity
  by_cases h : I.Nonempty
  · obtain ⟨z,hz,he⟩ := nearest h x
    refine le_trans ?_ (Finset.single_le_sum hn hz)
    have hbase : (surfaceSeeds I f).base x = (pairCut d L (separation I x)).base x :=
      ite_eq_left h
    rw [hbase,pairCut_base (separation_nn I x),he,distance_comm (d := d) x z,one_div (1+distance (d := d) z x),inv_pow]
    exact mul_le_of_le_one_left (hn z hz) (by norm_num)
  rw [show (surfaceSeeds I f).base x = 0 from ite_eq_right h]
  exact Finset.sum_nonneg hn

theorem surface_seed_sum (d : Dim) : ∃ K : ℝ, 0 < K ∧
    ∀ L : ℕ, ∀ [NeZero L], ∀ I : SetOfSites d L, ∀ f : V d L → ℝ,
      (∑ x, (surfaceSeeds I f).base x) ≤ K * I.card := by
  obtain ⟨K,hK,hs⟩ := weighted_kernel_mass d
  refine ⟨K,hK,?_⟩
  intro L inst I f
  refine (Finset.sum_le_sum fun x _ => diagonal_bound I f x).trans ?_
  rw [Finset.sum_comm,mul_comm K,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => le_trans ?_ (hs L z)
  refine Finset.sum_le_sum fun x _ => ?_
  have hx := distance_nonneg (d := d) z x
  rw [kernel,show 3*d.toNat+3 = (d.toNat+1) + (2*d.toNat+2) by omega,pow_add _ (d.toNat+1) (2*d.toNat+2)]
  exact le_of_eq (by field_simp)

lemma near_selected {f : V d L → ℝ} (h : I.Nonempty) (x y : V d L)
    (hxy : separation I x ≤ distance (d := d) x y) :
    (surfaceSeeds I f).pair x y = 1/2 :=
  (ite_eq_left h).trans (pairCut_pair_of_le (separation_nn I x) hxy)

end FromZero.Leaf
