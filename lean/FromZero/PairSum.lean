-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Matching
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- Two independent measures on preimages. An event has a witness in T
at which one of the preimages touches the added set. -/
lemma pair_union_estimate {ι κ γ : Type} {I : Finset ι} {J : Finset κ} {T : Finset γ}
    {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ} {c e : γ → ℝ}
    {P : ι → γ → Prop} {Q : κ → γ → Prop} {R : ι → κ → Prop}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hc : ∀ u, 0 ≤ c u) (_he : ∀ u, 0 ≤ e u)
    (hf' : ∑ x ∈ I, f x ≤ a) (hg' : ∑ y ∈ J, g y ≤ b)
    (hp : ∀ u ∈ T, (∑ x ∈ I, f x * ind (P x u)) ≤ a * c u)
    (hq : ∀ u ∈ T, (∑ y ∈ J, g y * ind (Q y u)) ≤ b * e u)
    (hr : ∀ x ∈ I, ∀ y ∈ J, R x y → ∃ u ∈ T, P x u ∨ Q y u) :
    (∑ x ∈ I, ∑ y ∈ J, f x * g y * ind (R x y)) ≤
      a * b * ∑ u ∈ T, (c u + e u) := by
  have hi (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp
  have hw (x : ι) (hx : x ∈ I) (y : κ) (hy : y ∈ J) :
      ind (R x y) ≤ ∑ u ∈ T, (ind (P x u) + ind (Q y u)) := by
    have h (u : γ) (_ : u ∈ T) : 0 ≤ ind (P x u) + ind (Q y u) :=
      add_nonneg (hi _) (hi _)
    by_cases he : R x y
    · obtain ⟨u,hu,hp⟩ := hr x hx y hy he
      refine le_trans ?_ (Finset.single_le_sum h hu)
      rcases hp with hp|hq
      · exact le_add_of_le_of_nonneg (by simp [ind,he,hp]) (hi _)
      · exact le_add_of_nonneg_of_le (hi _) (by simp [ind,he,hq])
    simpa [ind,he] using Finset.sum_nonneg h
  calc
    _ ≤ ∑ x ∈ I, ∑ y ∈ J, f x * g y * ∑ u ∈ T, (ind (P x u) + ind (Q y u)) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hw x hx y hy) (mul_nonneg (hf x) (hg y))
    _ = ∑ u ∈ T, ((∑ x ∈ I, f x * ind (P x u)) * (∑ y ∈ J, g y) +
        (∑ x ∈ I, f x) * ∑ y ∈ J, g y * ind (Q y u)) := by
      simp_rw [Finset.mul_sum (s := T)]
      simp_rw [Finset.sum_comm (s := J) (t := T)]
      rw [Finset.sum_comm (s := I) (t := T)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      refine (add_le_add
        (mul_le_mul (hp u hu) hg' (Finset.sum_nonneg fun y _ => hg y) (mul_nonneg ha (hc u)))
        (mul_le_mul hf' (hq u hu) (Finset.sum_nonneg fun y _ => mul_nonneg (hg y) (hi _)) ha)
        ).trans_eq ?_
      ring

end FromZero.Match
