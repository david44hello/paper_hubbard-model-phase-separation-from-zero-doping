-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiberSum
public import FromZero.TwoMeans
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X B : Config A} {π τ β : Pairs A}

def DependsOn (X B : Config A) (t : Pairs A → ℝ) :=
  ∀ π τ, Valid X π → Valid X τ →
    (∀ u ∈ B, ∀ v, incident π u v ↔ incident τ u v) → t π = t τ

lemma depends_on_matching (X : Config A) (hβ : Valid B β) :
    DependsOn X B (fun τ => ind (β ⊆ τ)) := by
  intro π τ _ _ he
  have he' (p : A × A) (hp : p ∈ β) : p ∈ π ↔ p ∈ τ := by
    have hh : (false,p.1) ∈ B :=
      (Finset.mem_filter.mp (hβ.2.1 (Finset.mem_image_of_mem Prod.fst hp))).2
    simpa [incident] using he _ hh (true,p.2)
  have h : β ⊆ π ↔ β ⊆ τ :=
    ⟨fun h _ hp => (he' _ hp).mp (h hp),fun h _ hp => (he' _ hp).mpr (h hp)⟩
  simp [ind,h]

lemma allowed_union (ha : allowed X) (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card) : allowed (X ∪ B) := by
  have he : holes (X ∪ B) = holes X ∪ holes B := by ext x; simp [holes]
  have hf : doubles (X ∪ B) = doubles X ∪ doubles B := by ext x; simp [doubles]
  have hh : Disjoint (holes X) (holes B) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp hd (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  rw [allowed,he,hf,Finset.card_union_of_disjoint hh]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb.symm.le)

lemma marks_extension (hd : Disjoint X B) (hb : (holes B).card = (doubles B).card)
    (hv : Valid B β) (hτ : Valid (X ∪ B) τ) (hs : β ⊆ τ) :
    marks (X ∪ B) τ = marks X (τ \ β) := by
  have he : marks B β = ∅ := by
    apply Finset.card_eq_zero.mp
    have hh := marks_card hv
    omega
  have hr := valid_seed_rest hτ hs (Finset.empty_subset (marks (X ∪ B) τ))
  rw [seedSet_balanced hb hv] at hr
  have h := marks_seed_union (show B ⊆ X ∪ B from Finset.subset_union_right) hv hr
  rw [Finset.union_sdiff_of_subset hs,he,Finset.empty_union,Finset.union_sdiff_cancel_right hd] at h
  exact h

theorem add_density (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hd : Disjoint X B) (hb : (holes B).card = (doubles B).card)
    (hv : Valid B β) (g : A → ℝ) :
    mean W (X ∪ B) false (fun τ => ind (β ⊆ τ) * ∑ x ∈ marks (X ∪ B) τ, g x) =
      mean W (X ∪ B) false (fun τ => ind (β ⊆ τ)) * count W X g := by
  rw [count_eq_mean,← conditioned_extension W hw hs ha hd hb hv]
  unfold mean
  refine congrArg (· / partition W (X ∪ B) false) (Finset.sum_congr rfl fun τ hτ => ?_)
  dsimp only
  by_cases he : β ⊆ τ
  · rw [marks_extension hd hb hv (Finset.mem_filter.mp hτ).2 he]
  simp [ind,he]

lemma size_addition {dist : A → A → ℝ} {r : ℕ} (hb : addition dist r X B) :
    (B.card : ℝ) ≤ 2*r := by
  have h := (card_split B).1
  have he := hb.2.2.1
  have ht := hb.2.2.2.1
  exact_mod_cast (by omega : B.card ≤ 2*r)

end FromZero.Match
