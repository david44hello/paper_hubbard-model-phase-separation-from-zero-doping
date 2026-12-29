-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepInsertion
public import FromZero.SeedTotal
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    {X B : Config (V d L)} {z : V d L} {F : Pairs (V d L) → Pairs (V d L)}
    {C K : ℝ} {r : ℕ}

def atHit (s : Seeds (V d L)) (X B : Config (V d L)) (z : V d L)
    (π τ : Pairs (V d L)) :=
  seedAllowance X π (s.base z) (singleCost (d := d) s z) (pairCost (d := d) s z)
    (hitAt B τ)

theorem seed_projection (hs : s.bounded) (hd : Disjoint X B)
    (hF : Projection (law (d := d) s) X B false z C F) (hk : 0 ≤ K)
    (f : Pairs (V d L) → ℝ)
    (hh : ∀ π ∈ matchings X, ∀ τ ∈ matchings (X ∪ B), Keeps B τ π →
      f τ ≤ K * atHit (d := d) s X B z π τ) :
    mean (law (d := d) s) (X ∪ B) false f ≤
      K * C * seedMean (d := d) s X z := by
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  rw [mean_by_mass,regroup hF.1,seedMean,mean_by_mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun π hπ => ?_
  have hp := allowance_projection hF hd hπ (show 0 ≤ s.base z from (hs.2 z z).1)
    (singleCost_nonneg (d := d) hs z) (pairCost_nonneg (d := d) hs z)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hp hk).trans_eq ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ => ?_
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hτ
    have hkeep : Keeps B τ π := he ▸ hF.2.1 τ hm
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hh π hπ τ hm hkeep) (massAt_nonneg hw hs _ _ _)
  simp only [projectedCost,mul_assoc]

def InitialBound {A : Type} [Fintype A] [DecidableEq A] (W : Weights A)
    (dist : A → A → ℝ) (r : ℕ) (C : ℝ) (X : Config A) :=
  (∑ B ∈ Finset.univ.filter (addition dist r X),
    startMean W (X ∪ B) (fun _ T => ind (¬Disjoint T B))) ≤
    C * (∑ x, W.seed.base x) + C * startMean W X (fun _ T => (doubles T).card) +
      C * count W X (fun x => W.seed.single x + W.seed.base x)

def InitialAt (d : Dim) (r : ℕ) (C₁ K : ℝ) :=
  ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
    s.good d.toNat r (distance (d := d)) C₁ κ →
      ∀ X B, allowed X → addition (distance (d := d)) r X B →
        ∀ z ∈ holes B,
          startMean (law (d := d) s) (X ∪ B) (fun _ T => ind (¬Disjoint T B)) ≤
            K * seedMean (d := d) s X z

lemma initial_nonneg (hs : s.bounded) (ha : allowed X) :
    let W := law (d := d) s
    0 ≤ (∑ z, s.base z) ∧
    0 ≤ startMean W X (fun _ T => (doubles T).card) ∧
    0 ≤ count W X (fun x => W.seed.single x + W.seed.base x) := by
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  refine ⟨Finset.sum_nonneg (fun z _ => (hs.2 z z).1),startMean_doubles_nonneg W hw hs ha,?_⟩
  exact count_nonnegative W X (fun π => (weight_pos W hw hs X false π).le) _
    (fun x => add_nonneg (hs.1 x).1 (hs.2 x x).1)

theorem insert_from_bound (d : Dim)
    (hi : ∀ r : ℕ, 3 ≤ r → ∀ C₁ : ℝ, 0 < C₁ → ∃ K, 0 < K ∧ InitialAt d r C₁ K) :
    InsertLaw d := by
  intro r hr C₁ hC
  obtain ⟨K,hk,hinit⟩ := hi r hr C₁ hC
  obtain ⟨J,hj,hstep⟩ := step_insertion d r hr C₁ hC
  obtain ⟨D,hd,hsum⟩ := sum_additions_le d r
  obtain ⟨M,hm,hg⟩ := weighted_kernel_mass d
  let C := J + D*K*(1+4*M)
  have hc : J ≤ C := le_add_of_nonneg_right (by positivity)
  have h₁ : D*K ≤ C := by unfold C; nlinarith only [hj,mul_pos (mul_pos hd hk) hm]
  have h₂ : D*K*M ≤ C := by unfold C; nlinarith only [hj,mul_pos hd hk,mul_pos (mul_pos hd hk) hm]
  have h₃ : D*K*(4*M) ≤ C := by unfold C; nlinarith only [hj,mul_pos hd hk]
  refine ⟨C,hj.trans_le hc,?_⟩
  intro L inst s κ hs X ha
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  constructor
  · intro R hR
    refine (hstep L s κ hs X ha R hR).trans (mul_le_mul_of_nonneg_right hc ?_)
    rw [step_sum]
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (mul_nonneg (massAt_nonneg hw hs.1 _ _ _) (massAt_nonneg hw hs.1 _ _ _))
        (Nat.cast_nonneg _)
  refine le_trans (hsum L X _ (fun z => K * seedMean (d := d) s X z)
    (fun z => mul_nonneg hk.le (seedMean_nonneg hs.1 X z))
    (fun B hb z hz => hinit L s κ hs X B ha hb z hz)) ?_
  rw [← Finset.mul_sum,← mul_assoc]
  have hM : GrowthBound (d := d) s M := hg L
  refine (mul_le_mul_of_nonneg_left (total_seedMean hs.1 hM ha) (mul_pos hd hk).le).trans ?_
  obtain ⟨hn,hp,hq⟩ := initial_nonneg hs.1 ha
  rw [add_right_comm (∑ z, s.base z),mul_add,mul_add,← mul_assoc (D*K) (4*M),← mul_assoc (D*K) M]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hn) (mul_le_mul_of_nonneg_right h₃ hp))
    (mul_le_mul_of_nonneg_right h₂ hq)

end FromZero.Match
