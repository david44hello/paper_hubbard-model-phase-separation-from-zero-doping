-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiberSum
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X B : Config A} {π τ : Pairs A} {x y : A} {u : Defect A}

lemma penalty_nonneg (hw : ∀ x y, 0 ≤ W.w x y)
    (u : Defect A) (z : A) (X : Config A) (π : Pairs A) :
    0 ≤ penalty W u z X π := by
  unfold penalty
  refine add_nonneg (by split <;> simp [hw]) (Finset.sum_nonneg fun p _ => ?_)
  split
  · exact add_nonneg (hw _ _) (hw _ _)
  exact le_rfl

lemma penalty_hole (W : Weights A) (z : A) (hπ : Valid X π) (hp : (x,y) ∈ π) :
    penalty W (false,x) z X π = W.w z y + W.w x z := by
  have hx : x ∉ marks X π := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨(x,y),hp,rfl⟩)
  unfold penalty
  rw [Finset.sum_eq_single_of_mem (x,y) hp]
  · simp [hx]
  intro p hp' hn
  have h : x ≠ p.1 := fun he => hn (hπ.2.2.2 hp' hp he.symm)
  simp [h]

lemma penalty_double (W : Weights A) (z : A) (hπ : Valid X π) (hp : (x,y) ∈ π) :
    penalty W (true,y) z X π = W.w z y + W.w x z := by
  unfold penalty
  rw [Finset.sum_eq_single_of_mem (x,y) hp]
  · simp
  intro p hp' hn
  have h : y ≠ p.2 := fun he => hn (hπ.2.2.1 hp' hp he.symm)
  simp [h]

lemma penalty_mark (W : Weights A) (z : A) (hx : x ∈ marks X π) :
    penalty W (false,x) z X π = W.w x z := by
  unfold penalty
  rw [Finset.sum_eq_zero]
  · simp [hx]
  intro p hp
  have h : x ≠ p.1 := fun he => (Finset.mem_sdiff.mp hx).2
    (Finset.mem_image.mpr ⟨p,hp,he.symm⟩)
  simp [h]

lemma penalty_hole_ge (hw : ∀ x y, 0 ≤ W.w x y) (z : A)
    (hπ : Valid X π) (hx : x ∈ holes X) :
    W.w x z ≤ penalty W (false,x) z X π := by
  by_cases hp : x ∈ π.image Prod.fst
  · obtain ⟨⟨x',y⟩,hy,rfl⟩ := Finset.mem_image.mp hp
    rw [penalty_hole W z hπ hy]
    exact le_add_of_nonneg_left (hw _ _)
  exact (penalty_mark W z (Finset.mem_sdiff.mpr ⟨hx,hp⟩)).symm.le

def Keeps (B : Config A) (τ π : Pairs A) :=
  ∀ p ∈ τ, (false,p.1) ∉ B → (true,p.2) ∉ B → p ∈ π

/-- For an old defect that did not touch the deleted set, a retained
pair keeps its entire penalty. A mark can only gain a partner term. -/
lemma penalty_kept (hw : ∀ x y, 0 ≤ W.w x y) (z : A) (hd : Disjoint X B)
    (hπ : Valid X π) (hτ : Valid (X ∪ B) τ)
    (hk : Keeps B τ π) (hu : u ∈ X) (hn : ¬hits τ u B) :
    penalty W u z (X ∪ B) τ ≤ penalty W u z X π := by
  have hnb := Finset.disjoint_left.mp hd hu
  rcases u with ⟨_|_,x⟩
  · have hx : x ∈ holes X := by simp [holes,hu]
    by_cases h : x ∈ τ.image Prod.fst
    · obtain ⟨⟨v,y⟩,hp,rfl⟩ := Finset.mem_image.mp h
      have hy : (true,y) ∉ B := fun h => hn ⟨(true,y),h,Or.inl ⟨rfl,rfl,hp⟩⟩
      rw [penalty_hole W z hτ hp,penalty_hole W z hπ (hk _ hp hnb hy)]
    have hm : x ∈ marks (X ∪ B) τ :=
      Finset.mem_sdiff.mpr ⟨by simp [holes,hu],h⟩
    rw [penalty_mark W z hm]
    exact penalty_hole_ge hw z hπ hx
  · have hx : x ∈ τ.image Prod.snd := by rw [hτ.1]; simp [doubles,hu]
    obtain ⟨⟨v,y⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    have hv : (false,v) ∉ B := fun h => hn ⟨(false,v),h,Or.inr ⟨rfl,rfl,hp⟩⟩
    rw [penalty_double W z hτ hp,penalty_double W z hπ (hk _ hp hv hnb)]

/-- Sum by holes. The partner term counts each paired doublon once. -/
lemma sum_penalty_holes (hw : ∀ x y, 0 ≤ W.w x y) (z : A)
    (hπ : Valid X π) :
    ∑ x ∈ holes X, penalty W (false,x) z X π ≤
      (∑ x, W.w x z) + ∑ y, W.w z y := by
  have he (x : A) (hx : x ∈ holes X) :
      penalty W (false,x) z X π =
        W.w x z + ∑ p ∈ π, if p.1 = x then W.w z p.2 else 0 := by
    by_cases h : x ∈ π.image Prod.fst
    · obtain ⟨⟨v,y⟩,hp,rfl⟩ := Finset.mem_image.mp h
      rw [penalty_hole W z hπ hp,Finset.sum_eq_single_of_mem (v,y) hp]
      · simp [add_comm]
      intro p hp' hn
      exact ite_eq_right (fun h => hn (hπ.2.2.2 hp' hp h))
    rw [penalty_mark W z (Finset.mem_sdiff.mpr ⟨hx,h⟩),Finset.sum_eq_zero,add_zero]
    exact fun p hp => ite_eq_right (fun h' => h (Finset.mem_image.mpr ⟨p,hp,h'⟩))
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_comm]
  apply add_le_add (Finset.sum_le_univ_sum_of_nonneg fun x => hw x z)
  calc
    _ = ∑ p ∈ π, W.w z p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have h : p.1 ∈ holes X := hπ.2.1 (Finset.mem_image_of_mem _ hp)
      simp [h]
    _ = ∑ y ∈ π.image Prod.snd, W.w z y := (Finset.sum_image hπ.2.2.1).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun y => hw z y

end FromZero.Match
