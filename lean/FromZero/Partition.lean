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

variable {A : Type} [Fintype A] [DecidableEq A]

theorem exists_matching {X : Config A} (h : allowed X) :
    (matchings X).Nonempty := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(doubles X)) (β := ↥(holes X))
    (by simpa only [Fintype.card_coe,allowed] using h)
  let edge := fun y : ↥(doubles X) => ((f y).val,y.val)
  let π := Finset.univ.image edge
  refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_,?_⟩⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
      exact z.property
    · intro hy
      let z : ↥(doubles X) := ⟨y,hy⟩
      exact Finset.mem_image.mpr ⟨edge z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,rfl⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    exact (f z).property
  · intro p hp q hq he
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (show p ∈ π from hp)
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (show q ∈ π from hq)
    exact congrArg edge (Subtype.ext he)
  · intro p hp q hq he
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (show p ∈ π from hp)
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (show q ∈ π from hq)
    exact congrArg edge (f.injective (Subtype.ext he))

theorem marks_card {X : Config A} {π : Pairs A} (h : Valid X π) :
    (marks X π).card + (doubles X).card = (holes X).card := by
  have hcard := Finset.card_sdiff_add_card_eq_card h.2.1
  rw [Finset.card_image_of_injOn h.2.2.2] at hcard
  rw [← h.1, Finset.card_image_of_injOn h.2.2.1]
  exact hcard

theorem weight_pos (W : Weights A) (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (X : Config A) (t : Bool) (π : Pairs A) : 0 < weight W X t π := by
  refine mul_pos (Finset.prod_pos fun p _ => mul_pos (hw _ _) ?_)
    (Finset.prod_pos fun x _ => ?_)
  · split
    · linarith [(hs.2 p.1 p.2).2]
    · exact zero_lt_one
  · split
    · linarith [(hs.1 x).2]
    · exact zero_lt_one

theorem partition_pos (W : Weights A) (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {X : Config A} (h : allowed X) (t : Bool) : 0 < partition W X t :=
  Finset.sum_pos (fun π _ => weight_pos W hw hs X t π) (exists_matching h)

theorem mean_const (W : Weights A) {X : Config A} {t : Bool} (h : 0 < partition W X t)
    (c : ℝ) : mean W X t (fun _ => c) = c := by
  rw [mean,← Finset.sum_mul]
  exact mul_div_cancel_left₀ c h.ne'

lemma count_eq_mean (W : Weights A) (X : Config A) (g : A → ℝ) :
    count W X g = mean W X false (fun π => ∑ x ∈ marks X π, g x) := by
  unfold count markProb mean
  simp_rw [← mul_div_assoc,← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [ind,mul_comm]

theorem sum_marks (W : Weights A) {X : Config A} (h : 0 < partition W X false) :
    (∑ x, markProb W X x) = ((holes X).card : ℝ) - (doubles X).card := by
  have he := count_eq_mean W X (fun _ => 1)
  simp only [count,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  rw [he,← mean_const W h (((holes X).card : ℝ) - (doubles X).card)]
  unfold mean
  congr 1
  refine Finset.sum_congr rfl fun π hp => congrArg (weight W X false π * ·) ?_
  apply eq_sub_of_add_eq
  dsimp only
  exact_mod_cast marks_card (Finset.mem_filter.mp hp).2

omit [Fintype A] [DecidableEq A] in
lemma kernel_pos {n : ℕ} {dist : A → A → ℝ} (hd : ∀ x y, 0 ≤ dist x y) (x y : A) :
    0 < kernel n dist x y := by
  have := hd x y
  unfold kernel
  positivity

theorem positive_law {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    (hs : s.bounded) {X : Config (V d L)} (h : allowed X) (t : Bool) :
    0 < partition (law (d := d) s) X t :=
  partition_pos _ (kernel_pos (n := d.toNat) (dist := distance (d := d))
    (fun _ _ => Real.sqrt_nonneg _)) hs h t

/-- Actual charge identity, including configurations with both kinds at a site. -/
theorem torus_mass {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    (hs : s.bounded) {X : Config (V d L)} (h : allowed X) :
    (∑ x, markProb (law (d := d) s) X x) + (doubles X).card = (holes X).card :=
  sub_eq_iff_eq_add.mp (sum_marks _ (positive_law (d := d) hs h false)).symm |>.symm

end FromZero.Match
