-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SpliceHits
public import FromZero.FiberInduction
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X : Config A} {T : Finset A} {π : Pairs A} {a b : A} {K H : ℝ}

lemma weight_splice_self (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    (hw₁ : W.w a b ≤ 1) (ha : (false,a) ∉ X) (hb : (true,b) ∉ X)
    (hπ : Valid X π) (t : Bool) :
    weight W (X ∪ {(false,a),(true,b)}) t (splice a b π a) ≤ weight W X t π := by
  let D : Config A := {(false,a),(true,b)}
  let δ : Pairs A := {(a,b)}
  have he : splice a b π a = δ ∪ π := by
    ext ⟨v,w⟩
    simp [splice_mem,δ]
  have hd : Disjoint X D := by simp [D,ha,hb]
  have h₁ : doubles D = {b} := by ext x; simp [doubles,D]
  have h₂ : holes D = {a} := by ext x; simp [holes,D]
  have hv : Valid D δ := by simp [Valid,h₁,h₂,δ,Set.InjOn]
  have hr : (X ∪ D) \ D = X := Finset.union_sdiff_cancel_right hd
  have hp : Valid ((X ∪ D) \ D) π := by rw [hr]; exact hπ
  have hδ : weight W D t δ ≤ 1 := by
    have hem : marks D δ = ∅ := by simp [marks,h₂,δ]
    rw [weight,hem,Finset.prod_empty,mul_one,Finset.prod_singleton]
    refine le_trans (mul_le_of_le_one_right (hw _ _) ?_) hw₁
    split
    · exact sub_le_self _ (hs.2 a b).1
    · exact le_rfl
  rw [he,weight_matching_extension W (show D ⊆ X ∪ D from Finset.subset_union_right) hv hp t,hr]
  exact mul_le_of_le_one_left (weight_nonneg W hw hs _ _ _) hδ

lemma fiber_le_splice {F : Pairs A → Pairs A}
    (hπ : Valid X π) (hb : (true,b) ∉ X)
    (he : ∀ τ ∈ matchings (X ∪ {(false,a),(true,b)}), ∃ x ∈ insert a (holes X),
         τ = splice a b (F τ) x)
    (f : Pairs A → ℝ) (hf : ∀ τ, 0 ≤ f τ) :
    (∑ τ ∈ fiber (X ∪ {(false,a),(true,b)}) F π, f τ) ≤
      ∑ x ∈ insert a (holes X), f (splice a b π x) := by
  rw [← Finset.sum_image (splice_inj hπ hb a).injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun τ _ _ => hf τ)
  intro τ hτ
  obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hτ
  obtain ⟨x,hx,he⟩ := he τ hm
  rw [hg] at he
  exact Finset.mem_image.mpr ⟨x,hx,he.symm⟩

theorem contracts_splice (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    (hw₁ : W.w a b ≤ 1) (ha : (false,a) ∉ X) (hb : (true,b) ∉ X)
    (ht : T.Nonempty) (hk : 1 ≤ K) (hh : 0 ≤ H)
    (hmass : ∀ z ∈ T, (∑ x, W.w x z) + (∑ y, W.w z y) ≤ H)
    (hmap : ∃ F : Pairs A → Pairs A,
      (matchings (X ∪ {(false,a),(true,b)})).image F = matchings X ∧
      (∀ τ ∈ matchings (X ∪ {(false,a),(true,b)}), Keeps {(false,a),(true,b)} τ (F τ)) ∧
      ∀ τ ∈ matchings (X ∪ {(false,a),(true,b)}), ∃ x ∈ insert a (holes X),
        τ = splice a b (F τ) x)
    (hwt : ∀ z ∈ T, ∀ π ∈ matchings X, ∀ x ∈ holes X, ∀ t : Bool,
      weight W (X ∪ {(false,a),(true,b)}) t (splice a b π x) ≤
        K * penalty W (false,x) z X π * weight W X t π) :
    Contracts W X {(false,a),(true,b)} T (K*(1+H)) := by
  obtain ⟨F,hf,hkeep,he⟩ := hmap
  refine ⟨F,hf,hkeep,fun t π hπ => ?_⟩
  have hv : Valid X π := (Finset.mem_filter.mp hπ).2
  have hn : 0 ≤ weight W X t π := weight_nonneg W hw hs _ _ _
  have hp := zero_le_one.trans hk
  constructor
  · obtain ⟨z,hz⟩ := ht
    refine (fiber_le_splice hv hb he _ (weight_nonneg W hw hs _ t)).trans ?_
    have haa : a ∉ holes X := by simp [holes,ha]
    rw [Finset.sum_insert haa]
    refine (add_le_add (weight_splice_self hw hs hw₁ ha hb hv t)
      (Finset.sum_le_sum fun x hx => hwt z hz π hπ x hx t)).trans ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
    have hsum := (sum_penalty_holes hw z hv).trans (hmass z hz)
    conv_lhs => lhs; rw [← one_mul (weight W X t π)]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ((add_le_add hk
      (mul_le_mul_of_nonneg_left hsum hp)).trans_eq (by ring)) hn
  intro u hu z hz
  let D : Config A := {(false,a),(true,b)}
  refine (fiber_le_splice hv hb he (fun τ =>
    if hits τ u D then weight W (X ∪ D) t τ else 0) (fun τ => by
      split
      · exact weight_nonneg W hw hs _ _ _
      · exact le_rfl)).trans ?_
  by_cases hex : ∃ x ∈ insert a (holes X), hits (splice a b π x) u D
  · obtain ⟨x,hx,hhit⟩ := hex
    have hx' := (Finset.mem_insert.mp hx).resolve_left (splice_hit hv ha hb hu hhit).1
    rw [Finset.sum_eq_single_of_mem x hx]
    · rw [ite_eq_left hhit]
      refine (hwt z hz π hπ x hx' t).trans ?_
      rw [splice_hit_penalty W z hv ha hb hu hhit]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hp (by linarith)) (penalty_nonneg hw _ _ _ _)) hn
    intro y _ hne
    exact ite_eq_right fun h => hne (splice_hit_unique hv ha hb hu h hhit)
  rw [Finset.sum_eq_zero (fun x hx => ite_eq_right (fun h => hex ⟨x,hx,h⟩))]
  exact mul_nonneg (mul_nonneg (by positivity) (penalty_nonneg hw _ _ _ _)) hn

end FromZero.Match
