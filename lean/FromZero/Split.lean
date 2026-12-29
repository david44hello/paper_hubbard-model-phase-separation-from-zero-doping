-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Positivity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable (W : Weights A) (X : Config A)

lemma mark_ne_partner (π τ : Pairs A) (x : A)
    (hx : x ∈ marks X π) (hy : x ∉ marks X τ) :
    (doubles (component π τ (false,x))).Nonempty := by
  have he : x ∈ τ.image Prod.fst := by
    by_contra ha
    exact hy (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, ha⟩)
  obtain ⟨⟨u,v⟩,hp,rfl⟩ := Finset.mem_image.mp he
  have edge : linked π τ (false,u) (true,v) := .inr (.inl ⟨rfl,rfl,hp⟩)
  exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.single edge⟩⟩⟩

lemma mean_mul (r : ℝ) (f : Pairs A → ℝ) :
    mean W X false (fun π => r * f π) = r * mean W X false f := by
  rw [mean,mean,← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / partition W X false) (Finset.sum_congr rfl (fun _ _ => by ring))

lemma mean_sub (f g : Pairs A → ℝ) :
    mean W X false (fun π => f π - g π) = mean W X false f - mean W X false g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib,sub_div]

lemma mean_sum {ι : Type} (I : Finset ι) (f : ι → Pairs A → ℝ) :
    mean W X false (fun π => ∑ i ∈ I, f i π) = ∑ i ∈ I, mean W X false (f i) := by
  simp only [mean,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]

lemma mean_mono (hw : ∀ π, 0 ≤ weight W X false π) (hz : 0 < partition W X false)
    {f g : Pairs A → ℝ} (h : ∀ π, f π ≤ g π) : mean W X false f ≤ mean W X false g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (h π) (hw π)) hz.le

lemma two_mono (hw : ∀ π, 0 ≤ weight W X false π) (hz : 0 < partition W X false)
    {f g : Pairs A → Pairs A → ℝ} (h : ∀ π τ, f π τ ≤ g π τ) : two W X f ≤ two W X g :=
  mean_mono W X hw hz fun π => mean_mono W X hw hz (h π)

lemma two_scaled_sum (g : A → ℝ) (f : A → Pairs A → Pairs A → ℝ) :
    (∑ x, g x * two W X (f x)) = two W X (fun π τ => ∑ x, g x * f x π τ) := by
  unfold two
  simp_rw [mean_sum, mean_mul]

lemma independent_mark (hz : 0 < partition W X false) (x : A) :
    two W X (fun π τ => ind (x ∈ marks X π) * (1 - ind (x ∈ marks X τ))) =
      markProb W X x * (1-markProb W X x) := by
  let f : Pairs A → ℝ := fun π => ind (x ∈ marks X π)
  have h : two W X (fun π τ => f π * (1 - f τ)) =
      mean W X false (fun π => f π * (1 - mean W X false f)) := by
    simp_rw [two,mean_mul,mean_sub, mean_const W hz 1]
  rw [show (fun π τ => ind (x ∈ marks X π) * (1 - ind (x ∈ marks X τ))) =
    (fun π τ => f π * (1 - f τ)) from rfl,h]
  simp_rw [mul_comm (f _) (1 - mean W X false f),mean_mul]
  exact mul_comm _ _

/-- The split-mark part of Corollary 4.2 uses the two independent draws
only. If the second matching covers x, its partner is in the component. -/
theorem split_mark (hw : ∀ π, 0 ≤ weight W X false π) (hz : 0 < partition W X false)
    (x : A) (hp : markProb W X x ≤ 1/2) : markProb W X x ≤
    2 * two W X (fun π τ => ind (x ∈ marks X π ∧
      (doubles (component π τ (false,x))).Nonempty)) := by
  have hn : 0 ≤ markProb W X x := by
    refine div_nonneg (Finset.sum_nonneg fun π _ => mul_nonneg (hw π) ?_) hz.le
    dsimp only [ind]
    split <;> simp
  have hl : markProb W X x * (1 - markProb W X x) ≤
      two W X (fun π τ => ind (x ∈ marks X π ∧
        (doubles (component π τ (false,x))).Nonempty)) := by
    rw [← independent_mark W X hz]
    apply two_mono W X hw hz
    intro π τ
    by_cases hx : x ∈ marks X π
    · by_cases hy : x ∈ marks X τ
      · simp [ind,hx,hy]; split <;> norm_num
      · simp [ind,hx,hy,mark_ne_partner X π τ x hx hy]
    · simp [ind,hx]
  linarith only [hl,mul_le_mul_of_nonneg_left hp hn]

theorem split_cost (hw : ∀ π, 0 ≤ weight W X false π) (hz : 0 < partition W X false)
    (g : A → ℝ) (hg : ∀ x, 0 ≤ g x) (hp : ∀ x, 0 < g x → markProb W X x ≤ 1/2) :
    count W X g ≤ 2 * pathCost W X g := by
  let f := fun x (π τ : Pairs A) => ind (x ∈ marks X π ∧
    (doubles (component π τ (false,x))).Nonempty)
  have h (x : A) : g x * markProb W X x ≤ 2 * (g x * two W X (f x)) := by
    rcases (hg x).eq_or_lt with h|h
    · simp [← h]
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (split_mark W X hw hz x (hp x h)) (hg x)
  have hl := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [← Finset.mul_sum,two_scaled_sum] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left (two_mono W X hw hz ?_) (by norm_num))
  intro π τ
  rw [← Finset.sum_subset (Finset.subset_univ (marks X π))
    (f := fun x => g x * f x π τ) (by intro x _ hx; simp [f,ind,hx])]
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hg x)
  unfold f ind
  split
  · rename_i he
    exact_mod_cast Finset.card_pos.mpr he.2
  · exact Nat.cast_nonneg _

end FromZero.Match
