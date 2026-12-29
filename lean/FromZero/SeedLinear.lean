-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Split
public import FromZero.Labels
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

private lemma map_profile_sum {A : Type} {ι : Type*}
    (T : (A → ℝ) →ₗ[ℝ] ℝ) (I : Finset ι) (g : ι → A → ℝ) :
    T (fun x => ∑ i ∈ I, g i x) = ∑ i ∈ I, T (g i) := by
  have he : (fun x => ∑ i ∈ I, g i x) = ∑ i ∈ I, g i := by
    funext x
    rw [Finset.sum_apply]
  rw [he,map_sum]

variable {A : Type} [Fintype A] [DecidableEq A]
variable (W : Weights A) (X : Config A)

lemma mean_add (f g : Pairs A → ℝ) :
    mean W X false (fun π => f π + g π) =
      mean W X false f + mean W X false g := by
  simp only [mean,mul_add,Finset.sum_add_distrib,add_div]

lemma count_add (f g : A → ℝ) :
    count W X (fun x => f x + g x) = count W X f + count W X g := by
  simp only [count,add_mul,Finset.sum_add_distrib]

lemma count_mul (r : ℝ) (g : A → ℝ) :
    count W X (fun x => r * g x) = r * count W X g := by
  simp only [count,Finset.mul_sum,mul_assoc]

lemma pathCost_add (f g : A → ℝ) :
    pathCost W X (fun x => f x + g x) = pathCost W X f + pathCost W X g := by
  simp only [pathCost,two,add_mul,Finset.sum_add_distrib,mean_add]

lemma pathCost_mul (r : ℝ) (g : A → ℝ) :
    pathCost W X (fun x => r * g x) = r * pathCost W X g := by
  unfold pathCost two
  rw [← mean_mul]
  apply congrArg (mean W X false)
  funext π
  rw [← mean_mul]
  apply congrArg (mean W X false)
  funext τ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Linearity holds even when the matching partition vanishes. -/
def countLinear : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun := count W X
  map_add' := fun f g => count_add W X f g
  map_smul' := fun r g => count_mul W X r g

def pathCostLinear : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun := pathCost W X
  map_add' := fun f g => pathCost_add W X f g
  map_smul' := fun r g => pathCost_mul W X r g

lemma count_sum {ι : Type*} (I : Finset ι) (g : ι → A → ℝ) :
    count W X (fun x => ∑ i ∈ I, g i x) = ∑ i ∈ I, count W X (g i) :=
  map_profile_sum (countLinear W X) I g

lemma pathCost_sum {ι : Type*} (I : Finset ι) (g : ι → A → ℝ) :
    pathCost W X (fun x => ∑ i ∈ I, g i x) = ∑ i ∈ I, pathCost W X (g i) :=
  map_profile_sum (pathCostLinear W X) I g

lemma count_scaled_sum {ι : Type*} (I : Finset ι) (r : ι → ℝ) (g : ι → A → ℝ) :
    count W X (fun x => ∑ i ∈ I, r i * g i x) =
      ∑ i ∈ I, r i * count W X (g i) := by
  rw [count_sum W X I (fun i x => r i * g i x)]
  exact Finset.sum_congr rfl fun i _ => count_mul W X (r i) (g i)

lemma pathCost_scaled_sum {ι : Type*} (I : Finset ι) (r : ι → ℝ) (g : ι → A → ℝ) :
    pathCost W X (fun x => ∑ i ∈ I, r i * g i x) =
      ∑ i ∈ I, r i * pathCost W X (g i) := by
  rw [pathCost_sum W X I (fun i x => r i * g i x)]
  exact Finset.sum_congr rfl fun i _ => pathCost_mul W X (r i) (g i)

lemma mean_nonnegative (hw : ∀ π, 0 ≤ weight W X false π)
    (f : Pairs A → ℝ) (hf : ∀ π, 0 ≤ f π) :
    0 ≤ mean W X false f :=
  div_nonneg (Finset.sum_nonneg fun π _ => mul_nonneg (hw π) (hf π))
    (Finset.sum_nonneg fun π _ => hw π)

lemma count_nonnegative (hw : ∀ π, 0 ≤ weight W X false π)
    (g : A → ℝ) (hg : ∀ x, 0 ≤ g x) : 0 ≤ count W X g := by
  rw [count_eq_mean]
  apply mean_nonnegative W X hw
  intro π
  exact Finset.sum_nonneg fun x _ => hg x

lemma pathCost_nonnegative (hw : ∀ π, 0 ≤ weight W X false π)
    (g : A → ℝ) (hg : ∀ x, 0 ≤ g x) : 0 ≤ pathCost W X g := by
  unfold pathCost two
  apply mean_nonnegative W X hw
  intro π
  apply mean_nonnegative W X hw
  intro τ
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hg x) (Nat.cast_nonneg _)

lemma bare_weight_nonnegative {d : Dim} {L : ℕ} [NeZero L]
    (D : Config (V d L)) (π : Pairs (V d L)) :
    0 ≤ weight (bare (d := d)) D false π := by
  refine (weight_pos _ ?_ ?_ _ _ _).le
  · exact kernel_pos (n := d.toNat) (dist := distance (d := d))
      (fun _ _ => Real.sqrt_nonneg _)
  · simp [bare,law,Seeds.bounded]

end Match

open Match Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L) {U : ℝ}

/-- The unscaled profile of the union of the nonfull base cubes. -/
def seedBaseProfile (s : G.Record) : V d L → ℝ :=
  decay G ((N G s).biUnion (cube G.q)) (d.toNat+2)

/-- The coefficient of a read block before the common inverse square root.
A full block still contributes its noise term. -/
def seedNodeWeight (U b c₅ : ℝ) (i : ℕ) (m : Mark) : ℝ :=
  G.steep U b c₅ i ^ 2 / G.scale U i ^ (2*d.toNat) *
    (ind (m ≠ .full) + G.noise U b c₅ i ^ 2)

/-- Evaluate the block profiles with the functional T, skipping unread blocks. -/
def seedNodeSum (U b c₅ : ℝ) (s : G.Record) (T : (V d L → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
    if s i a = .none then 0 else
      seedNodeWeight G U b c₅ i (s i a) * T (profile G i a)

lemma seedBaseProfile_nonnegative (s : G.Record) (x : V d L) :
    0 ≤ seedBaseProfile G s x :=
  decay_nonnegative G _ _ _

lemma profile_nonnegative (i : ℕ) (a x : V d L) : 0 ≤ profile G i a x :=
  decay_nonnegative G _ _ _

lemma seedNodeWeight_nonnegative (hu : 0 < U) (b c₅ : ℝ) (i : ℕ) (m : Mark) :
    0 ≤ seedNodeWeight G U b c₅ i m := by
  have hscale : 0 ≤ G.scale U i := div_nonneg (Nat.cast_nonneg _)
    (HubbardSurface.polaronR_pos d hu).le
  unfold seedNodeWeight
  refine mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hscale _))
    (add_nonneg ?_ (sq_nonneg _))
  unfold ind
  split <;> simp

lemma seedNodeSum_nonnegative (hu : 0 < U) (b c₅ : ℝ) (s : G.Record)
    (T : (V d L → ℝ) → ℝ)
    (hT : ∀ g : V d L → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ T g) :
    0 ≤ seedNodeSum G U b c₅ s T := by
  unfold seedNodeSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (seedNodeWeight_nonnegative G hu b c₅ i (s i a))
    (hT (profile G i a) (profile_nonnegative G i a))

/-- The defining seed identity as an equality of functions on the torus. -/
theorem seed_eq_sum (U b c₅ : ℝ) (s : G.Record) :
    seed G U b c₅ s =
      (G.scale U 0 ^ (d.toNat+2))⁻¹ • seedBaseProfile G s +
        (Real.sqrt U)⁻¹ •
          (∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
            (if s i a = .none then 0 else seedNodeWeight G U b c₅ i (s i a)) •
              profile G i a) := by
  funext x
  simp only [seed,seedBaseProfile,seedNodeWeight,Pi.add_apply,Pi.smul_apply,
    Finset.sum_apply,smul_eq_mul,ite_mul,zero_mul,div_eq_inv_mul]

/-- Distribute any real linear functional through both contributions
of the actual leaf seed. The identity holds for every record. -/
theorem map_seed (U b c₅ : ℝ) (s : G.Record) (T : (V d L → ℝ) →ₗ[ℝ] ℝ) :
    T (seed G U b c₅ s) =
      T (seedBaseProfile G s) / G.scale U 0 ^ (d.toNat+2) +
        (Real.sqrt U)⁻¹ * seedNodeSum G U b c₅ s T := by
  rw [seed_eq_sum G U b c₅ s]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,seedNodeSum,
    ite_mul,zero_mul,div_eq_inv_mul]

theorem pathCost_seed (U b c₅ : ℝ) (s : G.Record)
    (W : Weights (V d L)) (D : Config (V d L)) :
    pathCost W D (seed G U b c₅ s) =
      pathCost W D (seedBaseProfile G s) / G.scale U 0 ^ (d.toNat+2) +
        (Real.sqrt U)⁻¹ * seedNodeSum G U b c₅ s (pathCost W D) :=
  map_seed G U b c₅ s (pathCostLinear W D)

theorem count_seed (U b c₅ : ℝ) (s : G.Record)
    (W : Weights (V d L)) (D : Config (V d L)) :
    count W D (seed G U b c₅ s) =
      count W D (seedBaseProfile G s) / G.scale U 0 ^ (d.toNat+2) +
        (Real.sqrt U)⁻¹ * seedNodeSum G U b c₅ s (count W D) :=
  map_seed G U b c₅ s (countLinear W D)

/-- Exact decomposition of the path charge in Proposition 5.3. -/
theorem Jcost_decomposition (U b c₅ : ℝ) (s : G.Record) (X : Occupation d L) :
    Jcost G U b c₅ s X =
      pathCost (bare (d := d)) (defects (d := d) X)
        (decay G ((N G s).biUnion (cube G.q)) (d.toNat+2)) /
          G.scale U 0 ^ (d.toNat+2) +
      (Real.sqrt U)⁻¹ * seedNodeSum G U b c₅ s
        (pathCost (bare (d := d)) (defects (d := d) X)) :=
  pathCost_seed G U b c₅ s (bare (d := d)) (defects (d := d) X)

theorem seed_count_decomposition (U b c₅ : ℝ) (s : G.Record) (X : Occupation d L) :
    count (bare (d := d)) (defects (d := d) X) (seed G U b c₅ s) =
      count (bare (d := d)) (defects (d := d) X)
        (decay G ((N G s).biUnion (cube G.q)) (d.toNat+2)) /
          G.scale U 0 ^ (d.toNat+2) +
      (Real.sqrt U)⁻¹ * seedNodeSum G U b c₅ s
        (count (bare (d := d)) (defects (d := d) X)) :=
  count_seed G U b c₅ s (bare (d := d)) (defects (d := d) X)

/-- Discard the nonnegative base contribution and recover the entire
sum over read blocks with the exact square-root factor. -/
theorem seedNodeSum_le (hu : 0 < U) (b c₅ : ℝ) (s : G.Record)
    (T : (V d L → ℝ) →ₗ[ℝ] ℝ)
    (hT : ∀ g : V d L → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ T g) :
    seedNodeSum G U b c₅ s T ≤ Real.sqrt U * T (seed G U b c₅ s) := by
  have hscale : 0 ≤ G.scale U 0 := div_nonneg (Nat.cast_nonneg _)
    (HubbardSurface.polaronR_pos d hu).le
  apply (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hu)).mp
  rw [map_seed G U b c₅ s T]
  exact le_add_of_nonneg_left (div_nonneg
    (hT (seedBaseProfile G s) (seedBaseProfile_nonnegative G s))
    (pow_nonneg hscale _))

theorem pathCost_nodes_le (hu : 0 < U) (b c₅ : ℝ) (s : G.Record)
    (W : Weights (V d L)) (D : Config (V d L))
    (hw : ∀ π, 0 ≤ Match.weight W D false π) :
    seedNodeSum G U b c₅ s (pathCost W D) ≤
      Real.sqrt U * pathCost W D (seed G U b c₅ s) :=
  seedNodeSum_le G hu b c₅ s (pathCostLinear W D)
    (pathCost_nonnegative W D hw)

theorem count_nodes_le (hu : 0 < U) (b c₅ : ℝ) (s : G.Record)
    (W : Weights (V d L)) (D : Config (V d L))
    (hw : ∀ π, 0 ≤ Match.weight W D false π) :
    seedNodeSum G U b c₅ s (count W D) ≤
      Real.sqrt U * count W D (seed G U b c₅ s) :=
  seedNodeSum_le G hu b c₅ s (countLinear W D)
    (count_nonnegative W D hw)

/-- A pointwise bound at each read block suffices for an accumulated
charge. No restriction on the values of f at unread labels is needed. -/
theorem read_sum_le_seed (hu : 0 < U) (b c₅ : ℝ) (s : G.Record)
    (T : (V d L → ℝ) →ₗ[ℝ] ℝ)
    (hT : ∀ g : V d L → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ T g)
    (f : ℕ → V d L → Mark → ℝ)
    (hf : ∀ i : Fin (G.k+1), ∀ a ∈ G.centers i, s i a ≠ .none →
      f i a (s i a) ≤ seedNodeWeight G U b c₅ i (s i a) * T (profile G i a)) :
    (∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
      if s i a = .none then 0 else f i a (s i a)) ≤
        Real.sqrt U * T (seed G U b c₅ s) := by
  refine le_trans ?_ (seedNodeSum_le G hu b c₅ s T hT)
  unfold seedNodeSum
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a ha => ?_
  by_cases hm : s i a = .none
  · simp [hm]
  · rw [ite_eq_right hm,ite_eq_right hm]
    exact hf i a ha hm

/-- The complete read-block path sum is charged to the actual Jcost.
Neither admissibility of the defect configuration nor terminality of
the record is required for this estimate. -/
theorem read_pathCost_le_Jcost (hu : 0 < U) (b c₅ : ℝ)
    (s : G.Record) (X : Occupation d L) :
    (∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
      if s i a = .none then 0 else
        G.steep U b c₅ i ^ 2 / G.scale U i ^ (2*d.toNat) *
          (ind (s i a ≠ .full) + G.noise U b c₅ i ^ 2) *
          pathCost (bare (d := d)) (defects (d := d) X) (profile G i a)) ≤
      Real.sqrt U * Jcost G U b c₅ s X := by
  simpa only [seedNodeSum,seedNodeWeight,Jcost] using
    (pathCost_nodes_le G hu b c₅ s (bare (d := d)) (defects (d := d) X)
      (bare_weight_nonnegative (d := d) (defects (d := d) X)))

/-- The corresponding complete read-block count sum. -/
theorem read_count_le_seed (hu : 0 < U) (b c₅ : ℝ)
    (s : G.Record) (X : Occupation d L) :
    (∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
      if s i a = .none then 0 else
        G.steep U b c₅ i ^ 2 / G.scale U i ^ (2*d.toNat) *
          (ind (s i a ≠ .full) + G.noise U b c₅ i ^ 2) *
          count (bare (d := d)) (defects (d := d) X) (profile G i a)) ≤
      Real.sqrt U *
        count (bare (d := d)) (defects (d := d) X) (seed G U b c₅ s) := by
  simpa only [seedNodeSum,seedNodeWeight] using
    (count_nodes_le G hu b c₅ s (bare (d := d)) (defects (d := d) X)
      (bare_weight_nonnegative (d := d) (defects (d := d) X)))

/-- Combined form for the path and count terms of NodeBound.
The multiplier t may in particular be ε times the exchange coupling. -/
theorem read_pathCost_add_count_le (hu : 0 < U) (b c₅ : ℝ)
    (s : G.Record) (X : Occupation d L) {t : ℝ} (ht : 0 ≤ t) :
    let W := bare (d := d) (L := L)
    let D := defects (d := d) X
    (∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
      if s i a = .none then 0 else
        seedNodeWeight G U b c₅ i (s i a) *
          (pathCost W D (profile G i a) + t * count W D (profile G i a))) ≤
      Real.sqrt U * (Jcost G U b c₅ s X + t * count W D (seed G U b c₅ s)) := by
  let W := bare (d := d) (L := L)
  let D := defects (d := d) X
  let T := pathCostLinear W D + t • countLinear W D
  have hw : ∀ π, 0 ≤ Match.weight W D false π :=
    bare_weight_nonnegative (d := d) D
  have hT : ∀ g : V d L → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ T g := by
    intro g hg
    change 0 ≤ pathCost W D g + t * count W D g
    exact add_nonneg (pathCost_nonnegative W D hw g hg)
      (mul_nonneg ht (count_nonnegative W D hw g hg))
  exact seedNodeSum_le G hu b c₅ s T hT

end FromZero
