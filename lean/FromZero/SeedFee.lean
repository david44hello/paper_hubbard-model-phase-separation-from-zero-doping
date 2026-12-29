-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MovingSeeds
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X : Config A} {π P : Pairs A}
    {u : Defect A} {W : Weights A} {p v : A × A}

def startActive (W : Weights A) (X : Config A) (u : Defect A) :=
  started W X (fun π ρ T => ind (touch u T π ρ))

lemma endpoint_unique (hπ : Valid X π) (hp : p ∈ π) (hv : v ∈ π)
    (h : endpoint u p) (h' : endpoint u v) : p = v := by
  rcases h with rfl|rfl <;> rcases h' with he|he
  · exact hπ.2.2.2 hp hv (Prod.mk.inj he).2
  · simp at he
  · simp at he
  exact hπ.2.2.1 hp hv (Prod.mk.inj he).2

lemma ind_nonnegative (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp

lemma selected_active (hπ : Valid X π) (hp : P ⊆ π) (H : Finset A) (ρ : Pairs A) :
    (∑ p ∈ P, ind (endpoint u p)) ≤ ind (touch u (firstSet π ρ (seedSet P H)) π ρ) := by
  by_cases he : ∃ p ∈ P, endpoint u p
  · obtain ⟨p,hp',he⟩ := he
    have hx : (false,p.1) ∈ firstSet π ρ (seedSet P H) :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p.1,Finset.mem_union_right _
          (Finset.mem_image_of_mem Prod.fst hp'),rfl⟩))
    have hy : (true,p.2) ∈ firstSet π ρ (seedSet P H) :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p.2,Finset.mem_image_of_mem Prod.snd hp',rfl⟩))
    have ht : touch u (firstSet π ρ (seedSet P H)) π ρ := by
      rcases he with rfl|rfl
      · exact ⟨hx,Or.inl ⟨_,hy,Or.inl ⟨rfl,rfl,hp hp'⟩⟩⟩
      exact ⟨hy,Or.inl ⟨_,hx,Or.inr ⟨rfl,rfl,hp hp'⟩⟩⟩
    rw [Finset.sum_eq_single_of_mem p hp']
    · simp [ind,he,ht]
    intro v hv hn
    have hn' : ¬endpoint u v := fun h => hn (endpoint_unique hπ (hp hv) (hp hp') h he)
    simp [ind,hn']
  rw [Finset.sum_eq_zero (fun p h => by simp [ind,show ¬endpoint u p from fun h' => he ⟨p,h,h'⟩])]
  exact ind_nonnegative _

lemma pairFee_le_seedAvg (hs : W.seed.bounded) (hπ : Valid X π) (ρ : Pairs A) (u : Defect A) :
    pairFee W.seed u π ≤
      seedAvg W X π (fun S => ind (touch u (firstSet π ρ S) π ρ)) := by
  rw [pairFee,← bernoulli_sum_selected (fun p : A × A => W.seed.pair p.1 p.2)
    (fun p => ind (endpoint u p)) π,seedAvg]
  refine Finset.sum_le_sum fun P hp => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (le_bernoulli_average hs.1 (fun H _ => selected_active hπ (Finset.mem_powerset.mp hp) H ρ))
    (bernoulli_nonneg (fun p : A × A => hs.2 p.1 p.2) _ _)

theorem pairFee_le_active (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (u : Defect A) :
    mean W X false (pairFee W.seed u) ≤ startActive W X u := by
  have hz := partition_pos W hw hs ha false
  unfold startActive
  rw [← seedSignal_move,← seed_expect_signal,two]
  refine mean_mono_valid W hw hs ha false fun π hπ => ?_
  rw [← mean_const W hz (pairFee W.seed u π)]
  refine mean_mono_valid W hw hs ha false fun ρ _ => ?_
  refine (pairFee_le_seedAvg hs hπ ρ u).trans ?_
  refine seedAvg_mono hs fun P _ H _ => ind_mono ?_
  exact fun he => ⟨u,Finset.mem_singleton_self _,he.1,fun _ => he.2⟩

lemma fee_nonnegative (hs : W.seed.bounded) (X : Config A) (u : Defect A) (π : Pairs A) :
    0 ≤ pairFee W.seed u π ∧ 0 ≤ markFee W.seed u X π :=
  ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (hs.2 _ _).1 (ind_nonnegative _),
   mul_nonneg (hs.1 _).1 (ind_nonnegative _)⟩

theorem penaltyStart_eq (W : Weights A) (X : Config A) (κ : ℝ) (u : Defect A) :
    penaltyStart W X κ u = startActive W X u + κ^2 * mean W X false (markFee W.seed u X) := by
  unfold penaltyStart startActive
  cases he : u.1
  · unfold markFee
    simp only [Bool.false_eq_true,ite_false,he,true_and,mean_mul,markProb,mul_assoc]
  simp [markFee,he,ind,mean]

end FromZero.Match
