-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.AddedSeedTrace
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X B : Config A}
    {π τ : Pairs A} {K b : ℝ} {m : A → ℝ} {p : A × A → ℝ}

def seedAllowance (X : Config A) (π : Pairs A) (b : ℝ) (m : A → ℝ) (p : A × A → ℝ)
    (H : Defect A → ℝ) :=
  b + (∑ x ∈ marks X π, m x * H (false,x)) +
    ∑ v ∈ π, p v * (H (false,v.1) + H (true,v.2))

def hitAt (B : Config A) (τ : Pairs A) (u : Defect A) := ind (hits τ u B)

omit [Fintype A] [DecidableEq A] in
lemma hitAt_nonneg (B : Config A) (τ : Pairs A) (u : Defect A) :
    0 ≤ hitAt B τ u := by unfold hitAt ind; split <;> simp

lemma seed_allowance_bounds (hb : 0 ≤ b) (hm : ∀ x, 0 ≤ m x) (hp : ∀ v, 0 ≤ p v)
    (X B : Config A) (π τ : Pairs A) :
    let C := seedAllowance X π b m p (hitAt B τ)
    b ≤ C ∧
    (∀ x ∈ marks X π, hits τ (false,x) B → m x ≤ C) ∧
    ∀ v ∈ π, hits τ (false,v.1) B ∨ hits τ (true,v.2) B → p v ≤ C := by
  have hm₀ (x : A) (_ : x ∈ marks X π) := mul_nonneg (hm x) (hitAt_nonneg B τ (false,x))
  have hp₀ (v : A × A) (_ : v ∈ π) := mul_nonneg (hp v)
    (add_nonneg (hitAt_nonneg B τ (false,v.1)) (hitAt_nonneg B τ (true,v.2)))
  have h₁ := Finset.sum_nonneg hm₀
  have h₂ := Finset.sum_nonneg hp₀
  unfold seedAllowance
  refine ⟨(le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂),?_,?_⟩
  · intro x hx hhit
    have h := Finset.single_le_sum hm₀ hx
    rw [show hitAt B τ (false,x) = 1 by simp [hitAt,ind,hhit],mul_one] at h
    exact h.trans ((le_add_of_nonneg_left hb).trans (le_add_of_nonneg_right h₂))
  intro v hv hh
  have h : 1 ≤ hitAt B τ (false,v.1) + hitAt B τ (true,v.2) := by
    rcases hh with hl|hr
    · exact le_add_of_le_of_nonneg (by simp [hitAt,ind,hl]) (hitAt_nonneg _ _ _)
    · exact le_add_of_nonneg_of_le (hitAt_nonneg _ _ _) (by simp [hitAt,ind,hr])
  exact (le_mul_of_one_le_right (hp v) h).trans
    ((Finset.single_le_sum hp₀ hv).trans (le_add_of_nonneg_left (add_nonneg hb h₁)))

/-- The cost of a seed meeting the added defects is controlled by
the original edges or marks which have acquired a new partner. -/
theorem seed_witness {s : Seeds A}
    (hπ : Valid X π) (hτ : Valid (X ∪ B) τ) (hkeep : Keeps B τ π)
    (hd : Disjoint X B) (hbal : (holes B).card = (doubles B).card)
    (hk : 0 ≤ K) (hb : 0 ≤ b) (hm : ∀ x, 0 ≤ m x) (hp : ∀ v, 0 ≤ p v)
    (hi : ∀ a b', (false,a) ∈ B → (true,b') ∈ B → s.pair a b' ≤ K*b)
    (ha : ∀ a, (false,a) ∈ B →
      (∀ x, s.single a ≤ K*m x) ∧ ∀ x y, s.pair a y ≤ K*p (x,y))
    (hc : ∀ b', (true,b') ∈ B →
      (∀ x, s.pair x b' ≤ K*m x) ∧ ∀ x y, s.pair x b' ≤ K*p (x,y)) :
    let C := K * seedAllowance X π b m p (hitAt B τ)
    (∀ v ∈ τ, (false,v.1) ∈ B ∨ (true,v.2) ∈ B → s.pair v.1 v.2 ≤ C) ∧
    (∀ x ∈ marks (X ∪ B) τ, (false,x) ∈ B → s.single x ≤ C) := by
  obtain ⟨hb',hm',hp'⟩ := seed_allowance_bounds hb hm hp X B π τ
  constructor
  · rintro ⟨x,y⟩ hv h
    change (false,x) ∈ B ∨ (true,y) ∈ B at h
    by_cases hx : (false,x) ∈ B
    · by_cases hy : (true,y) ∈ B
      · exact (hi x y hx hy).trans (mul_le_mul_of_nonneg_left hb' hk)
      have he : y ∈ doubles (X ∪ B) := hτ.1 ▸ Finset.mem_image_of_mem Prod.snd hv
      obtain ⟨v,hv'⟩ := old_double_class hπ
        ((Finset.mem_union.mp (Finset.mem_filter.mp he).2).resolve_right hy)
      have hh : hits τ (true,y) B := ⟨(false,x),hx,Or.inr ⟨rfl,rfl,hv⟩⟩
      exact ((ha x hx).2 v y).trans (mul_le_mul_of_nonneg_left (hp' _ hv' (.inr hh)) hk)
    have hy := h.resolve_left hx
    have he : x ∈ holes (X ∪ B) := hτ.2.1 (Finset.mem_image_of_mem Prod.fst hv)
    have hh : hits τ (false,x) B := ⟨(true,y),hy,Or.inl ⟨rfl,rfl,hv⟩⟩
    rcases old_hole_class π
        ((Finset.mem_union.mp (Finset.mem_filter.mp he).2).resolve_right hx) with hm|⟨v,hv'⟩
    · exact ((hc y hy).1 x).trans (mul_le_mul_of_nonneg_left (hm' x hm hh) hk)
    exact ((hc y hy).2 x v).trans (mul_le_mul_of_nonneg_left (hp' _ hv' (.inl hh)) hk)
  intro x hx hB
  obtain ⟨z,hz,h⟩ := added_mark_hit hd hbal hπ hτ hkeep hx hB
  exact ((ha x hB).1 z).trans (mul_le_mul_of_nonneg_left (hm' z hz h) hk)

end FromZero.Match
