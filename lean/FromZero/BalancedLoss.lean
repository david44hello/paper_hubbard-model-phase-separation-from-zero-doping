-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RouteLoss
public import FromZero.SiteRates
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

omit [Fintype A] [DecidableEq A] in
lemma aligns_subset (h : X ⊆ Y) : Aligns X Y id :=
  ⟨rfl,fun _ hT => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans h),
    fun _ _ _ _ he => he⟩

omit [Fintype A] in
lemma Aligns.bigger (hf : Aligns X Y f) (B : Config A) : Aligns X (Y ∪ B) f :=
  ⟨hf.1,fun T hT => (aligns_subset (show Y ⊆ Y ∪ B from Finset.subset_union_left)).2.1
    _ (hf.2.1 T hT),hf.2.2⟩

lemma Tracks.addition_end (hb : addition dist r X B) (hy : Disjoint Y B) :
    addition dist r Y B := ⟨hy,hb.2⟩

/-- For the smaller endpoint perform the moves first. For the
larger endpoint add the balanced set before any of the moves.
Both compositions give exactly the same alignment. -/
theorem Tracks.with_addition (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hd : ∀ a b, dist a b = dist b a)
    (hc : 0 < C) (hl : ∀ X, allowed X → StepBound W dist r κ C X)
    (hk : 1 ≤ K) (h : Transfers W dist r κ K)
    (hf : Tracks Q B dist r X Y j f) (hj : j ≤ 2*r)
    (ha : allowed X) (hi : admissible X I) (hb : addition dist r X B) (hy : Disjoint Y B) :
    let l := loss X f (phaseProb W X I) (phaseProb W (Y ∪ B) (pushRule f I))
    l ≤ 2 * routeFactor K C r * (priceAt W κ X Q I + phaseHit W (X ∪ B) B I) ∧
    l ≤ 2 * routeFactor K C r * (priceAt W κ (Y ∪ B) Q (pushRule f I) +
      phaseHit W (Y ∪ B) B (pushRule f I)) := by
  intro l
  have hX := allowed_union ha hb.1 hb.2.2.1
  have hI := admissible_add hi hb
  obtain ⟨hY,hJ⟩ := hf.admissible_end ha hi
  obtain ⟨hZ,hT⟩ := hf.enlarge.admissible_end hX hI
  have p := phase_unit hw hs ha hi
  have q := phase_unit hw hs hY hJ
  have p' := phase_unit hw hs hX hI
  have q' := phase_unit hw hs hZ hT
  have ht := (hf.enlarge.costs hd hk h hX hI).2
  have hcoef := (route_coeff hk hc hj).2.1
  constructor
  · refine (loss_chain p q q' hf.aligns (aligns_subset Finset.subset_union_left)).trans ?_
    have h₁ := (hf.loss_both hw hs hd hc hl hk h hj ha hi).1
    have h₂ := phase_loss_add (hl _ hY) hJ (Tracks.addition_end hb hy)
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left ht.2 hc.le)
    rw [← mul_assoc] at h₃
    have h₄ := h₃.trans (mul_le_mul_of_nonneg_right hcoef (phaseHit_nonneg hw hs hX B I))
    rw [mul_add,mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      (mul_le_mul_of_nonneg_left h₄ (by norm_num))
  refine (loss_chain p p' q' (aligns_subset Finset.subset_union_left) hf.enlarge.aligns).trans ?_
  have h₁ := (hf.enlarge.loss_both hw hs hd hc hl hk h hj hX hI).2
  have h₂ := phase_loss_add (hl _ ha) hi hb
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left ht.1 hc.le)
  rw [← mul_assoc] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right hcoef (phaseHit_nonneg hw hs hZ B _))
  rw [mul_add,mul_assoc (2:ℝ),mul_assoc (2:ℝ),add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₄ (by norm_num))

end FromZero.Match
