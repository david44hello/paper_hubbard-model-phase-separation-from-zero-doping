-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Margins
public import FromZero.Charge
public import FromZero.TreeMass
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Whitney Match
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

lemma reach_corner {i : ℕ} {a y : V d L} (hy : y ∈ G.baseSet i a)
    (p : V d L → Prop)
    (hstep : ∀ x ∈ G.baseSet i a, ∀ z ∈ G.baseSet i a, torusMaxDist x z ≤ G.q → (p x ↔ p z)) :
    p a ↔ p y := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
  have he := mem_latBox_zero.mp hk
  let path := fun n : ℕ => fun j => min (k j) (n:ℤ)
  have hm (n : ℕ) : stepBy G.q a (path n) ∈ G.baseSet i a := by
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
  have hend : path (G.mult i) = k := funext fun j => min_eq_left (he j).2.le
  simpa only [hend] using hs (G.mult i)

lemma zero_parts (hu : 0 < U) {A : SetOfSites d L}
    (hz : pay G U s X A = 0) :
    (∀ x ∈ A, x ∉ mixed G s) ∧ (∀ x ∈ A, x ∉ occupied G s) ∧
    ∀ x ∈ A, x ∈ F G s → ∀ y ∈ A, y ∈ few G s → ¬torusMaxDist x y ≤ G.q := by
  have hp := unit_volume_pos G hu 0
  have hr := Sec1.rhoStarConst_pos d
  have hm (x : V d L) : 0 ≤ u G U X 0 x :=
    div_nonneg (n_nonnegative G X 0 x) (by positivity)
  have hi (x y : V d L) : 0 ≤ ind (torusMaxDist x y ≤ G.q) := by
    unfold ind
    split <;> simp
  have h₁ : 0 ≤ ∑ x ∈ A ∩ mixed G s, (1 + u G U X 0 x) :=
    Finset.sum_nonneg fun x _ => add_nonneg zero_le_one (hm x)
  have h₂ (x : V d L) : 0 ≤ ∑ y ∈ A ∩ few G s, ind (torusMaxDist x y ≤ G.q) :=
    Finset.sum_nonneg fun y _ => hi x y
  have h₂' := Finset.sum_nonneg (s := A ∩ F G s) fun x _ => h₂ x
  have h₃ : 0 ≤ ((A ∩ occupied G s).card : ℝ) / G.scale U 0 ^ d.toNat := by positivity
  unfold pay at hz
  refine ⟨?_,?_,?_⟩
  · intro x ha hx
    have h := Finset.single_le_sum (s := A ∩ mixed G s) (f := fun z => 1 + u G U X 0 z)
      (fun z _ => add_nonneg zero_le_one (hm z)) (Finset.mem_inter.mpr ⟨ha,hx⟩)
    linarith only [h,hz,h₂',h₃,hm x]
  · intro x ha hx
    have hcard : 0 < (A ∩ occupied G s).card :=
      Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨ha,hx⟩⟩
    have h := div_pos (Nat.cast_pos.mpr hcard) (pow_pos hp d.toNat)
    linarith only [h,hz,h₁,h₂']
  · intro x ha hx y hb hy hxy
    have h := Finset.single_le_sum (s := A ∩ few G s) (f := fun z => ind (torusMaxDist x z ≤ G.q))
      (fun z _ => hi x z) (Finset.mem_inter.mpr ⟨hb,hy⟩)
    rw [ind,ite_eq_left hxy] at h
    have h' := Finset.single_le_sum (s := A ∩ F G s) (fun z _ => h₂ z) (Finset.mem_inter.mpr ⟨ha,hx⟩)
    linarith only [h,h',hz,h₁,h₃]

theorem empty_block (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : s ∈ leaves G) (hx : amp G U b c₅ s X ≠ 0)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i)
    (hn : nonfull G s i a) (hz : pay G U s X (G.triple i a) = 0) :
    G.baseSet i a ⊆ voids G s := by
  have hin : G.baseSet i a ⊆ G.triple i a := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,hx⟩
    rw [Whitney.torusMaxDist_self]; omega
  obtain ⟨hm,ho,hf⟩ := zero_parts G hu hz
  have hc (x) (hx : x ∈ G.baseSet i a) : x ∈ F G s ∨ x ∈ voids G s := by
    have hcorner : x ∈ G.centers 0 := by
      rw [base_corners]
      rw [block_membership G hi ha] at hx
      exact (Finset.mem_filter.mp hx).1
    rcases in_some_class G s hcorner with h|h|h|h
    · exact .inl h
    · exact (hm _ (hin hx) h).elim
    · exact (ho _ (hin hx) h).elim
    · exact .inr h
  have stop (x) (hx : x ∈ G.baseSet i a) (y) (hy : y ∈ G.baseSet i a)
      (hd : torusMaxDist x y ≤ G.q) (h : x ∈ F G s) : y ∈ F G s :=
    (hc y hy).resolve_right (fun he => hf _ (hin hx) h _ (hin hy) (Finset.mem_union_right _ he) hd)
  have home (x) (hx : x ∈ G.baseSet i a) : a ∈ F G s ↔ x ∈ F G s :=
    reach_corner G hx (· ∈ F G s) fun y hy z hz hd =>
      ⟨stop y hy z hz hd,stop z hz y hy (by rwa [Whitney.torusMaxDist_comm])⟩
  intro x he
  apply (hc x he).resolve_left
  intro hf'
  have hsub : G.baseSet i a ⊆ F G s := fun y hy => (home y hy).mp ((home x he).mpr hf')
  exact hn.2 (all_full G hu hb hs hx hi ha hn.1 hsub)

theorem void_law (d : Dim) : VoidLaw d := by
  intro b hb M _ c₅ _
  apply Eventually.of_forall
  intro S
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U hu
  intro L inst G _ s hs X _ hx z hz hn h
  exact empty_block G hu hb hs hx le_rfl hz hn h

theorem corollary_of_leaf (h : proposition_6_1) : corollary_7_2 :=
  small_conclusion h mass_law void_law

end FromZero
