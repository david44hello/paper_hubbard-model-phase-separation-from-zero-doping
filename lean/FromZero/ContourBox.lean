-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourSetup
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}


lemma few_small (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (hX : amp G U b c t X ≠ 0)
    (hx : x ∈ few G t) : u G U X 0 x ≤ 1/4 := by
  have h : x ∈ G.centers 0 ∧ (G.tag t 0 x = .low ∨ G.tag t 0 x = .negative) := by
    unfold few occupied voids at hx
    rw [Finset.mem_union,in_cells,in_cells] at hx
    exact hx.elim (fun h => ⟨h.1,.inl h.2⟩) (fun h => ⟨h.1,.inr h.2⟩)
  have he := factor_ne_zero G hX (Nat.zero_le _) h.1
  by_contra! hgt
  have hlarge : 1 ≤ 8 * u G U X 0 x / b - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hb.1]
    linarith only [hgt,hb.2]
  have hsat : ramp (8 * u G U X 0 x / b - 1) = Real.pi/2 := by
    rw [ramp,min_eq_left (hlarge.trans (le_max_right _ _)),mul_one]
  rcases h.2 with h|h <;> simp [Labels.factor,h,hsat] at he

lemma local_parts (hu : 0 < U) (t : G.Record) (X : Occupation d L) (A : SetOfSites d L) :
    (∑ x ∈ A ∩ mixed G t, (1 + u G U X 0 x)) ≤ pay G U t X A ∧
    (∑ x ∈ A ∩ F G t, ∑ y ∈ A ∩ few G t, ind (torusMaxDist x y ≤ G.q)) ≤ pay G U t X A := by
  have hp := unit_volume_pos G hu 0
  have hρ := Sec1.rhoStarConst_pos d
  have h₁ : 0 ≤ ∑ x ∈ A ∩ mixed G t, (1 + u G U X 0 x) :=
    Finset.sum_nonneg fun x _ => add_nonneg zero_le_one
      (div_nonneg (n_nonnegative G X 0 x) (by positivity))
  have h₂ : 0 ≤ ∑ x ∈ A ∩ F G t, ∑ y ∈ A ∩ few G t, ind (torusMaxDist x y ≤ G.q) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ind_nonnegative _
  unfold pay
  exact ⟨(le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right (by positivity)),
    (le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right (by positivity))⟩

lemma mixed_paid (hu : 0 < U) {A : SetOfSites d L} (hx : x ∈ A) (hm : x ∈ mixed G t) :
    1 ≤ pay G U t X A := by
  have hp := unit_volume_pos G hu 0
  have hρ := Sec1.rhoStarConst_pos d
  have hn (y : V d L) : 0 ≤ u G U X 0 y :=
    div_nonneg (n_nonnegative G X 0 y) (by positivity)
  refine le_trans ?_ (local_parts G hu t X A).1
  exact (le_add_of_nonneg_right (hn x)).trans (Finset.single_le_sum
    (fun y _ => add_nonneg zero_le_one (hn y)) (Finset.mem_inter.mpr ⟨hx,hm⟩))

lemma pair_paid (hu : 0 < U) {A : SetOfSites d L} {y : V d L}
    (hx : x ∈ A) (hf : x ∈ F G t) (hy : y ∈ A) (hv : y ∈ few G t)
    (hxy : torusMaxDist x y ≤ G.q) : 1 ≤ pay G U t X A := by
  refine le_trans ?_ (local_parts G hu t X A).2
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => ind_nonnegative _) (Finset.mem_inter.mpr ⟨hx,hf⟩))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => ind_nonnegative _)
    (Finset.mem_inter.mpr ⟨hy,hv⟩))
  exact (show ind (torusMaxDist x y ≤ G.q) = 1 from ite_eq_left hxy).ge

lemma reach_box {m : ℕ} {a y : V d L} (hy : y ∈ gridBox d L G.q m a)
    (p : V d L → Prop)
    (hstep : ∀ x ∈ gridBox d L G.q m a, ∀ z ∈ gridBox d L G.q m a, torusMaxDist x z ≤ G.q → (p x ↔ p z)) :
    p a ↔ p y := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
  have he := mem_latBox_zero.mp hk
  let path := fun n : ℕ => fun j => min (k j) (n:ℤ)
  have hm (n : ℕ) : stepBy G.q a (path n) ∈ gridBox d L G.q m a := by
    refine Finset.mem_image.mpr ⟨path n,mem_latBox_zero.mpr ?_,rfl⟩
    intro j
    have := he j
    dsimp only [path]
    omega
  have hs (n : ℕ) : p a ↔ p (stepBy G.q a (path n)) := by
    induction n with
    | zero =>
      have h0 : stepBy G.q a (path 0) = a := by
        funext j
        simp [path,stepBy,min_eq_right (he j).1]
      rw [h0]
    | succ n ih =>
      refine ih.trans (hstep _ (hm n) _ (hm (n+1)) ?_)
      have hu (j) : -((1:ℕ):ℤ) ≤ (path n - path (n+1)) j ∧
          (path n - path (n+1)) j ≤ (1:ℕ) := by
        simp only [Pi.sub_apply,path]
        omega
      have ht := step_distance (q := G.q) (r := 1) (stepBy G.q a (path (n+1))) hu
      rw [near,← stepBy_add,add_sub_cancel,one_mul] at ht
      exact ht
  have hend : path m = k := funext fun j => min_eq_left (he j).2.le
  simpa only [hend] using hs m

end FromZero.Contours
