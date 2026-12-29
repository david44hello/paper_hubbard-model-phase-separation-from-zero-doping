-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstHit
public import FromZero.AddDensity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {B X Y : Config A} {z : A} {C : ℝ}

def massAt (W : Weights A) (X : Config A) (t : Bool) (π : Pairs A) :=
  weight W X t π / partition W X t

lemma mean_by_mass (W : Weights A) (X : Config A) (t : Bool) (g : Pairs A → ℝ) :
    mean W X t g = ∑ π ∈ matchings X, massAt W X t π * g π := by
  simp only [mean,massAt,div_mul_eq_mul_div,Finset.sum_div]

lemma massAt_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (X : Config A) (t : Bool) (π : Pairs A) : 0 ≤ massAt W X t π :=
  div_nonneg (weight_pos W hw hs _ _ _).le
    (partition_nonneg W (fun x y => (hw x y).le) hs _ _)

lemma regroup {F : Pairs A → Pairs A} (hf : (matchings Y).image F = matchings X)
    (g : Pairs A → ℝ) :
    (∑ τ ∈ matchings Y, g τ) = ∑ π ∈ matchings X, ∑ τ ∈ fiber Y F π, g τ := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have ht : F τ ∈ matchings X := hf ▸ Finset.mem_image_of_mem F hτ
  simp [ht]

def Projection (W : Weights A) (X B : Config A) (t : Bool) (z : A) (K : ℝ)
    (F : Pairs A → Pairs A) :=
  (matchings (X ∪ B)).image F = matchings X ∧
  (∀ τ ∈ matchings (X ∪ B), Keeps B τ (F τ)) ∧
  ∀ π ∈ matchings X,
    (∑ τ ∈ fiber (X ∪ B) F π, massAt W (X ∪ B) t τ) ≤ K * massAt W X t π ∧
    ∀ u ∉ B,
      (∑ τ ∈ fiber (X ∪ B) F π, massAt W (X ∪ B) t τ * ind (hits τ u B)) ≤
        K * massAt W X t π * penalty W u z X π

lemma ratio_of_fiber {p q α β : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : 0 ≤ C) (hβ : 0 ≤ β) (hr : p ≤ C*q) (h : α ≤ C*β) :
    α / q ≤ C^2 * (β/p) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hq hp]
  exact (mul_le_mul h hr hp.le (mul_nonneg hc hβ)).trans_eq (by ring)

theorem projection_of_local {dist : A → A → ℝ} {r : ℕ}
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded) (hc : 0 < C)
    (hl : LocalBound W dist r C X) (ha : allowed X)
    (hb : addition dist r X B) (hz : z ∈ holes B) (t : Bool) :
    ∃ F, Projection W X B t z (C^2) F := by
  obtain ⟨⟨F,hf,hk,hbound⟩,hp⟩ := hl.2 B hb
  have hp₁ := partition_pos W hw hs ha t
  have hp₂ := partition_pos W hw hs (allowed_union ha hb.1 hb.2.2.1) t
  have hr := (hp t).1.1
  refine ⟨F,hf,hk,fun π hπ => ?_⟩
  obtain ⟨h₁,h₂⟩ := hbound t π hπ
  have hπ' := (weight_pos W hw hs X t π).le
  constructor
  · rw [← Finset.sum_filter] at h₁
    simp only [massAt,← Finset.sum_div]
    exact ratio_of_fiber hp₁ hp₂ hc.le hπ' hr h₁
  intro u hu
  have hpen := penalty_nonneg (W := W) (fun x y => (hw x y).le) u z X π
  by_cases ux : u ∈ X
  · have h := h₂ u ux z hz
    simp only [massAt,div_mul_eq_mul_div,← Finset.sum_div]
    rw [mul_assoc,div_mul_eq_mul_div,mul_comm (weight W X t π)]
    apply ratio_of_fiber hp₁ hp₂ hc.le (mul_nonneg hpen hπ') hr
    rw [fiber,Finset.sum_filter,← mul_assoc]
    simpa only [ite_and,ind,mul_ite,mul_one,mul_zero] using h
  have hn : ∀ τ ∈ fiber (X ∪ B) F π, ¬hits τ u B := by
    rintro τ hτ ⟨v,_,he⟩
    have hv : Valid (X ∪ B) τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
    have hm : u ∈ X ∪ B := incident_mem_right hv (Or.symm he)
    exact ux ((Finset.mem_union.mp hm).resolve_right hu)
  rw [Finset.sum_eq_zero (fun τ hτ => by simp [ind,hn τ hτ])]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (massAt_nonneg hw hs _ _ _)) hpen

end FromZero.Match
