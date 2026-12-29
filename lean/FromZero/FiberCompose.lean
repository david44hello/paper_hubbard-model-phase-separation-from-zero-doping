-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SplicePenalty
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X B D : Config A} {T : Finset A} {C K : ℝ}

def fiber (Y : Config A) (F : Pairs A → Pairs A) (π : Pairs A) :=
  (matchings Y).filter fun τ => F τ = π

def Contracts (W : Weights A) (X B : Config A) (T : Finset A) (C : ℝ) :=
  ∃ F : Pairs A → Pairs A, (matchings (X ∪ B)).image F = matchings X ∧
    (∀ τ ∈ matchings (X ∪ B), Keeps B τ (F τ)) ∧
    ∀ t, ∀ π ∈ matchings X,
      (∑ τ ∈ fiber (X ∪ B) F π, weight W (X ∪ B) t τ) ≤ C * weight W X t π ∧
      ∀ u ∈ X, ∀ z ∈ T,
        (∑ τ ∈ fiber (X ∪ B) F π, if hits τ u B then weight W (X ∪ B) t τ else 0) ≤
          C * penalty W u z X π * weight W X t π

lemma sum_fiber_comp {Y Z : Config A} {G : Pairs A → Pairs A}
    (hg : (matchings Z).image G = matchings Y)
    (F : Pairs A → Pairs A) (π : Pairs A) (f : Pairs A → ℝ) :
    (∑ τ ∈ fiber Z (F ∘ G) π, f τ) =
      ∑ σ ∈ fiber Y F π, ∑ τ ∈ fiber Z G σ, f τ := by
  simp only [fiber,Finset.sum_filter]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have ht : G τ ∈ matchings Y := hg ▸ Finset.mem_image_of_mem G hτ
  rw [Finset.sum_eq_single_of_mem (G τ) ht]
  · simp
  intro σ _ hn
  simp [Ne.symm hn]

lemma contracts_empty (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    (X : Config A) (T : Finset A) :
    Contracts W X ∅ T 1 := by
  unfold Contracts
  rw [Finset.union_empty]
  refine ⟨id,by simp,fun τ _ _ hp _ _ => hp,?_⟩
  intro t π hπ
  have he : fiber X id π = {π} := by ext τ; simp [fiber]; aesop
  rw [he,Finset.sum_singleton,one_mul]
  refine ⟨le_rfl,fun u _ z _ => ?_⟩
  simp only [Finset.sum_singleton,hits,Finset.notMem_empty,false_and,
    exists_false,ite_false,one_mul]
  exact mul_nonneg (penalty_nonneg hw _ _ _ _) (weight_nonneg W hw hs _ _ _)

theorem contracts_union (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    (hd : Disjoint X B) (hd' : Disjoint (X ∪ B) D) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hF : Contracts W X B T C) (hG : Contracts W (X ∪ B) D T K) :
    Contracts W X (B ∪ D) T (2*K*C) := by
  obtain ⟨F,hf,hkeep,hf'⟩ := hF
  obtain ⟨G,hg,hrest,hg'⟩ := hG
  unfold Contracts
  rw [← Finset.union_assoc]
  refine ⟨F ∘ G,by rw [← Finset.image_image,hg,hf],?_,?_⟩
  · intro τ hτ p hp hp₁ hp₂
    simp only [Finset.mem_union,not_or] at hp₁ hp₂
    have ht : G τ ∈ matchings (X ∪ B) := hg ▸ Finset.mem_image_of_mem G hτ
    exact hkeep _ ht _ (hrest _ hτ _ hp hp₁.2 hp₂.2) hp₁.1 hp₂.1
  intro t π hπ
  have hv : Valid X π := (Finset.mem_filter.mp hπ).2
  obtain ⟨hbase,hhit⟩ := hf' t π hπ
  constructor
  · rw [sum_fiber_comp hg]
    refine (Finset.sum_le_sum fun σ hσ => (hg' t σ (Finset.mem_filter.mp hσ).1).1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hbase hk).trans ?_
    have hp := weight_nonneg W hw hs X t π
    nlinarith only [mul_nonneg hk (mul_nonneg hc hp)]
  intro u hu z hz
  have hp := penalty_nonneg hw u z X π
  have hinner : ∀ σ ∈ fiber (X ∪ B) F π,
      (∑ τ ∈ fiber (X ∪ B ∪ D) G σ,
        if hits τ u (B ∪ D) then weight W (X ∪ B ∪ D) t τ else 0) ≤
      K * (if hits σ u B then weight W (X ∪ B) t σ else 0) +
        K * penalty W u z X π * weight W (X ∪ B) t σ := by
    intro σ hσ
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hσ
    have ht := weight_nonneg W hw hs (X ∪ B) t σ
    by_cases hh : hits σ u B
    · rw [ite_eq_left hh]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg hk hp) ht)
      refine le_trans ?_ (hg' t σ hm).1
      refine Finset.sum_le_sum fun τ _ => ?_
      split
      · exact le_rfl
      exact weight_nonneg W hw hs _ _ _
    rw [ite_eq_right hh,mul_zero,zero_add]
    have he' : Keeps B σ π := he ▸ hkeep σ hm
    have hpen := penalty_kept hw z hd hv (Finset.mem_filter.mp hm).2 he' hu hh
    refine le_trans ?_ ((hg' t σ hm).2 u (Finset.mem_union_left _ hu) z hz |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpen hk) ht))
    refine Finset.sum_le_sum fun τ hτ => ?_
    by_cases h : hits τ u D
    · rw [ite_eq_left h,ite_eq_left (show hits τ u (B ∪ D) from by
        obtain ⟨v,hv,h⟩ := h
        exact ⟨v,Finset.mem_union_right _ hv,h⟩)]
    have hno : ¬hits τ u (B ∪ D) := by
      rintro ⟨v,hv',hi⟩
      have hvd : v ∉ D := fun hd' => h ⟨v,hd',hi⟩
      have hvb := (Finset.mem_union.mp hv').resolve_right hvd
      have hud : u ∉ D := Finset.disjoint_left.mp hd' (Finset.mem_union_left _ hu)
      obtain ⟨hm',he'⟩ := Finset.mem_filter.mp hτ
      have hke : Keeps D τ σ := he' ▸ hrest τ hm'
      apply hh
      refine ⟨v,hvb,?_⟩
      rcases u with ⟨i,x⟩
      rcases v with ⟨j,y⟩
      rcases hi with ⟨hi,hj,he⟩|⟨hj,hi,he⟩ <;> simp only at hi hj <;> subst i <;> subst j
      · exact Or.inl ⟨rfl,rfl,hke _ he hud hvd⟩
      · exact Or.inr ⟨rfl,rfl,hke _ he hvd hud⟩
    rw [ite_eq_right h,ite_eq_right hno]
  rw [sum_fiber_comp hg]
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hhit u hu z hz) hk)
    (mul_le_mul_of_nonneg_left hbase (mul_nonneg hk hp))).trans_eq ?_
  ring

end FromZero.Match
