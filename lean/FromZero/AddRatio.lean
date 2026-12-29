-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TiltCost
public import FromZero.LocalProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-- The matching law obtained by adjoining fixed pairs on a balanced
addition has a normalized local density. Its bound is the reciprocal
of the lower bound on the extension probability. -/
theorem add_ratio {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {X B : Config A} {β : Pairs A}
    {t : Bool} {K : ℝ}
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hd : Disjoint X B) (hb : (holes B).card = (doubles B).card)
    (hβ : Valid B β) (hk : 0 < K)
    (hp : 1/K ≤ mean W (X ∪ B) t (fun τ => ind (β ⊆ τ))) :
    ∃ w, LocalRatio W (X ∪ B) B t K w ∧
      ∀ f : Pairs A → ℝ,
        mean W X t (fun π => f (β ∪ π)) =
          mean W (X ∪ B) t (fun τ => w τ * f τ) := by
  let p := mean W (X ∪ B) t (fun τ => ind (β ⊆ τ))
  have hpos : 0 < p := (div_pos zero_lt_one hk).trans_le hp
  have hbound : 1 / p ≤ K := by
    rw [div_le_iff₀ hpos,mul_comm]
    exact (div_le_iff₀ hk).mp hp
  have hdiv (g : Pairs A → ℝ) :
      mean W (X ∪ B) t (fun τ => g τ / p) = mean W (X ∪ B) t g / p := by
    simp only [div_eq_mul_inv,mean_push]
  refine ⟨fun τ => ind (β ⊆ τ) / p,⟨?_,?_,?_⟩,?_⟩
  · rw [hdiv]
    exact div_self hpos.ne'
  · intro τ _
    by_cases h : β ⊆ τ
    · simp only [ind,ite_eq_left h]
      exact ⟨(div_pos zero_lt_one hpos).le,hbound⟩
    · simp only [ind,ite_eq_right h,zero_div]
      exact ⟨le_rfl,hk.le⟩
  · intro π τ hπ hτ he
    exact congrArg (fun z : ℝ => z / p)
      (depends_on_matching (X ∪ B) hβ π τ hπ hτ
        (fun u hu => he u (Finset.mem_inter.mpr ⟨hu,Finset.mem_union_right X hu⟩)))
  intro f
  have he : (fun τ => ind (β ⊆ τ) / p * f τ) =
      (fun τ => (ind (β ⊆ τ) * f (β ∪ (τ \ β))) / p) := by
    funext τ
    by_cases h : β ⊆ τ
    · rw [Finset.union_sdiff_of_subset h,div_mul_eq_mul_div]
    · simp [ind,h]
  rw [he,hdiv,eq_div_iff hpos.ne',mul_comm]
  exact (conditioned_extension W hw hs ha hd hb hβ t (fun π => f (β ∪ π))).symm

end Match

end FromZero
