-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProof
public import FromZero.DiscountCover
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-! ## Comparison of the seed probabilities -/

/-- If at most one Bernoulli parameter changes, the comparison of
the individual probabilities gives a comparison of the entire
product with the same constant. The factor two handles an unselected
coordinate. -/
lemma bernoulli_le_mul_of_atMostOne {ι : Type} [DecidableEq ι]
    (D B : Finset ι) (f g : ι → ℝ) {c : ℝ} (hc : 2 ≤ c)
    (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) (1/2))
    (hone : ∀ x ∈ D, ∀ y ∈ D, f x ≠ g x → f y ≠ g y → x = y)
    (hfg : ∀ x ∈ D, f x ≤ c * g x) :
    bernoulli f D B ≤ c * bernoulli g D B := by
  unfold bernoulli
  refine prod_le_mul_prod_of_atMostOne D
    (fun x => if x ∈ B then f x else 1-f x)
    (fun x => if x ∈ B then g x else 1-g x)
    ((show (1:ℝ) ≤ 2 by norm_num).trans hc) ?_ ?_ ?_
  · intro x _
    split
    · exact (hg x).1
    exact sub_nonneg.mpr ((hg x).2.trans (by norm_num))
  · intro x hx y hy h₁ h₂
    exact hone x hx y hy
      (fun h => h₁ (congrArg (fun a : ℝ => if x ∈ B then a else 1-a) h))
      (fun h => h₂ (congrArg (fun a : ℝ => if y ∈ B then a else 1-a) h))
  intro x hx
  by_cases h : x ∈ B
  · simp only [ite_eq_left h]
    exact hfg x hx
  simp only [ite_eq_right h]
  have hn : 0 ≤ 1-g x := sub_nonneg.mpr ((hg x).2.trans (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hn)
  linarith only [hf x,(hg x).2]

/-- Uniform comparison factor for the selected and unselected
pair coordinates under a move of range `r`. -/
def pairSeedMoveFactor (n r : ℕ) (C : ℝ) : ℝ :=
  max 2 (C * (1+(r:ℝ))^(2*n+2) * (1+(r:ℝ))^(2*n+2))

lemma two_le_pairSeedMoveFactor (n r : ℕ) (C : ℝ) :
    2 ≤ pairSeedMoveFactor n r C := by
  unfold pairSeedMoveFactor
  exact le_max_left _ _

section SeedBounds

variable {A : Type} [Fintype A] [DecidableEq A]
    {X : Config A} {π : Pairs A} {u : Defect A} {z : A}
    {s : Seeds A} {dist : A → A → ℝ} {n r : ℕ} {C κ : ℝ}

/-- Only the pair incident to the moved defect can have a different
seed rate. Injectivity of the matching gives uniqueness of that pair. -/
lemma bernoulli_pair_move_le
    (hn : ∀ x y, 0 ≤ dist x y) (hd : ∀ x, dist x x = 0)
    (hs : s.good n r dist C κ) (hc : 0 < C)
    (hm : nearMove dist r X u z) (hπ : Valid X π) (P : Pairs A) :
    bernoulli (movedPairRate s u z) π P ≤
      pairSeedMoveFactor n r C * bernoulli (fun p => s.pair p.1 p.2) π P := by
  have hpoint (p : A × A) (hp : p ∈ π)
      (hne : movedPairRate s u z p ≠ s.pair p.1 p.2) : endpoint u p := by
    by_contra he
    have hx := cluster_pair_ends hπ hp
    have h₁ := (moved_site_cases hm.2.1 hx.1).resolve_right
      (fun h => he (Or.inl h.1))
    have h₂ := (moved_site_cases hm.2.1 hx.2).resolve_right
      (fun h => he (Or.inr h.1))
    apply hne
    simp only [movedPairRate,movePair,h₁,h₂]
  refine bernoulli_le_mul_of_atMostOne π P (movedPairRate s u z)
    (fun p => s.pair p.1 p.2) (two_le_pairSeedMoveFactor n r C)
    (fun p => (hs.1.2 (movePair u z p).1 (movePair u z p).2).1)
    (fun p => hs.1.2 p.1 p.2) ?_ ?_
  · intro p hp q hq hp' hq'
    exact endpoint_unique hπ hp hq (hpoint p hp hp') (hpoint q hq hq')
  intro p hp
  have hx := cluster_pair_ends hπ hp
  have hnear {i x} (h : (i,x) ∈ X) :
      dist x (moveSite u z i x) ≤ r := by
    rcases moved_site_cases hm.2.1 h with h|⟨hu,hz⟩
    · rw [h,hd]
      exact Nat.cast_nonneg _
    rw [hz]
    subst u
    exact hm.2.2
  have hbound {i x} (h : (i,x) ∈ X) :
      (1+dist x (moveSite u z i x))^(2*n+2) ≤ (1+(r:ℝ))^(2*n+2) :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (hn _ _))
      (add_le_add le_rfl (hnear h)) _
  refine (hs.2.2.2.2.1 p.1 p.2 (movePair u z p).1 (movePair u z p).2).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (hs.1.2 p.1 p.2).1
  unfold pairSeedMoveFactor
  refine le_trans ?_ (le_max_right _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound hx.1) hc.le) (hbound hx.2)
    (pow_nonneg (add_nonneg zero_le_one (hn _ _)) _) (by positivity)

/-- A changed single mark must occupy the original position of the
moved hole. The local modulus and `κ ≤ 1` give a factor of two for
its selected probability. -/
lemma bernoulli_mark_move_le
    (hs : s.good n r dist C κ) (hm : nearMove dist r X u z)
    (π : Pairs A) (H : Finset A) :
    bernoulli (movedMarkRate s u z) (marks X π) H ≤
      2 * bernoulli s.single (marks X π) H := by
  have hpoint (x : A) (hx : x ∈ marks X π)
      (hne : movedMarkRate s u z x ≠ s.single x) :
      u = (false,x) ∧ moveSite u z false x = z := by
    have h₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    exact (moved_site_cases hm.2.1 h₀).resolve_left
      (fun he => hne (congrArg s.single he))
  refine bernoulli_le_mul_of_atMostOne (marks X π) H
    (movedMarkRate s u z) s.single le_rfl
    (fun x => (hs.1.1 (moveSite u z false x)).1) hs.1.1 ?_ ?_
  · intro x hx y hy hx' hy'
    have he := (hpoint x hx hx').1.symm.trans (hpoint y hy hy').1
    exact (Prod.mk.inj he).2
  intro x hx
  by_cases he : movedMarkRate s u z x = s.single x
  · rw [he]
    linarith only [(hs.1.1 x).1]
  obtain ⟨hu,hz⟩ := hpoint x hx he
  unfold movedMarkRate
  rw [hz]
  subst u
  have h := (abs_le.mp (hs.2.2.1 x z hm.2.2)).1
  have hk := mul_le_mul_of_nonneg_right hs.2.1.2 (hs.1.1 x).1
  linarith only [h,hk]

/-- Compare the two independent seed products after pulling back
the moved seed configuration. The test function may be any
nonnegative function of that configuration. -/
lemma pick_move_le
    (hn : ∀ x y, 0 ≤ dist x y) (hd : ∀ x, dist x x = 0)
    (hs : s.good n r dist C κ) (hc : 0 < C)
    (hm : nearMove dist r X u z) (hπ : Valid X π)
    (g : Config A → ℝ) (hg : ∀ S, 0 ≤ g S) :
    pick (movePairs u z π) (marks (X.image (move u z)) (movePairs u z π))
      (fun p => s.pair p.1 p.2) s.single g ≤
    (pairSeedMoveFactor n r C * 2) *
      pick π (marks X π) (fun p => s.pair p.1 p.2) s.single
        (fun S => g (S.image (move u z))) := by
  have he := pick_move u z X π s (fun S => g (S.image (move u z)))
  simp only [image_move_involutive] at he
  rw [he]
  have hk : 0 ≤ pairSeedMoveFactor n r C :=
    (show (0:ℝ) ≤ 2 by norm_num).trans (two_le_pairSeedMoveFactor n r C)
  unfold pick
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun H _ => ?_
  have hp := bernoulli_pair_move_le hn hd hs hc hm hπ P
  have hq := bernoulli_mark_move_le hs hm π H
  have h₁ := bernoulli_nonneg (f := movedMarkRate s u z)
    (fun x => hs.1.1 (moveSite u z false x)) (marks X π) H
  have h₂ := bernoulli_nonneg (fun p : A × A => hs.1.2 p.1 p.2) π P
  have h := mul_le_mul hp hq h₁ (mul_nonneg hk h₂)
  rw [mul_mul_mul_comm] at h
  rw [← mul_assoc (pairSeedMoveFactor n r C * 2)]
  exact mul_le_mul_of_nonneg_right h (hg _)

end SeedBounds

/-! ## Transport of the first growth -/

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
/-- Filtering the first matching by the unseeded doublons commutes
with simultaneous relabeling of the matching and the seed set. -/
lemma move_filter_doubles (u : Defect A) (z : A) (π : Pairs A) (S : Config A) :
    ((movePairs u z π).filter fun p => (true,p.2) ∉ S.image (move u z)) =
      movePairs u z (π.filter fun p => (true,p.2) ∉ S) := by
  have he (p : A × A) :
      (true,(movePair u z p).2) ∈ S.image (move u z) ↔ (true,p.2) ∈ S := by
    change move u z (true,p.2) ∈ S.image (move u z) ↔ (true,p.2) ∈ S
    rw [mem_image_move,move_involutive u z _]
  ext q
  rw [← movePair_involutive u z q]
  simp only [Finset.mem_filter,movePair_mem_movePairs,he]

/-- The first growth is equivariant under a move, including the
deletion of pairs whose doublons were seeded. -/
lemma move_firstSet (u : Defect A) (z : A) (π τ : Pairs A) (S : Config A) :
    firstSet (movePairs u z π) (movePairs u z τ) (S.image (move u z)) =
      (firstSet π τ S).image (move u z) := by
  unfold firstSet
  rw [move_filter_doubles]
  simpa using
    move_grow u z S ∅ (π.filter fun p => (true,p.2) ∉ S) τ

/-- Expose the two original matching draws before the independent
seed choices and the deterministic first growth. -/
lemma started_eq_two_pick (W : Weights A) (X : Config A)
    (F : Pairs A → Pairs A → Config A → ℝ) :
    started W X F =
      two W X (fun π τ =>
        pick π (marks X π) (fun p => W.seed.pair p.1 p.2) W.seed.single
          (fun S => F π τ (firstSet π τ S))) := by
  rw [started_eq_two_seed]
  simp only [pick,firstSet,Finset.mul_sum,← mul_assoc]

/-! ## Reweighting the two original matchings -/

/-- Applying a bounded matching density independently to both draws
costs the square of its upper bound. The remaining comparison is
pointwise on pairs of valid original matchings. -/
lemma two_move_le_of_ratio {W : Weights A} {X : Config A}
    {u : Defect A} {z : A} {K D : ℝ} {w : Pairs A → ℝ}
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hr : LocalRatio W X {u} false K w)
    (he : ∀ g : Pairs A → ℝ,
      mean W (X.image (move u z)) false g =
        mean W X false (fun π => w π * g (movePairs u z π)))
    {f g : Pairs A → Pairs A → ℝ}
    (hf : ∀ π τ, 0 ≤ f π τ)
    (hfg : ∀ π, Valid X π → ∀ τ, Valid X τ →
      f (movePairs u z π) (movePairs u z τ) ≤ D * g π τ) :
    two W (X.image (move u z)) f ≤ (K*K*D) * two W X g := by
  have he₂ : two W (X.image (move u z)) f =
      two W X (fun π τ =>
        w π * w τ * f (movePairs u z π) (movePairs u z τ)) := by
    unfold two
    rw [he]
    refine mean_congr_valid W X false fun π _ => ?_
    rw [he,← mean_pull]
    refine mean_congr_valid W X false fun τ _ => ?_
    exact (mul_assoc _ _ _).symm
  rw [he₂,← two_mul]
  refine two_mono_valid hw hs ha fun π hπ τ hτ => ?_
  have hp := hr.2.1 π hπ
  have hq := hr.2.1 τ hτ
  have hk : 0 ≤ K := hp.1.trans hp.2
  have hprod : w π * w τ ≤ K*K := mul_le_mul hp.2 hq.2 hq.1 hk
  rw [mul_assoc (K*K)]
  exact mul_le_mul hprod (hfg π hπ τ hτ) (hf _ _) (mul_nonneg hk hk)

/-! ## Uniform comparison for the started law -/

/-- Uniform domination under one move. Each of the two bare matching
draws contributes `moveConst d r ^ 2`. The pair and mark seed products
contribute `pairSeedMoveFactor d.toNat r C₁` and `2`, respectively. -/
theorem started_dom (d : Dim) (r : ℕ) {C₁ : ℝ} (hc : 0 < C₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
    s.good d.toNat r (distance (d := d)) C₁ κ →
    ∀ (X : Config (V d L)) (u : Defect (V d L)) (z : V d L), allowed X →
      nearMove (distance (d := d)) r X u z →
    ∀ F : Pairs (V d L) → Pairs (V d L) → Config (V d L) → ℝ,
      (∀ p q T, 0 ≤ F p q T) →
      let W := law (d := d) s
      started W (X.image (move u z)) F ≤ C * started W X
        (fun p q T => F (movePairs u z p) (movePairs u z q) (T.image (move u z))) := by
  let K := moveConst d r ^ 2
  let B := pairSeedMoveFactor d.toNat r C₁
  have hk : 1 ≤ K := by
    apply one_le_pow₀
    unfold moveConst
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg r)))
  have hb : 1 ≤ B :=
    (show (1:ℝ) ≤ 2 by norm_num).trans (two_le_pairSeedMoveFactor d.toNat r C₁)
  refine ⟨K*K*(B*2),?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk hk)
      (one_le_mul_of_one_le_of_one_le hb (by norm_num))
  intro L inst s κ hs X u z ha hm F hF
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  obtain ⟨w,hr,he⟩ := move_ratio hs.1 hm false X (Finset.Subset.refl _) ha
  dsimp only
  rw [started_eq_two_pick,started_eq_two_pick]
  refine two_move_le_of_ratio (W := W) (D := B*2) hw hs.1 ha hr he ?_ ?_
  · intro π τ
    unfold pick
    refine Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun H _ =>
      mul_nonneg (mul_nonneg
        (bernoulli_nonneg (fun p : V d L × V d L => hs.1.2 p.1 p.2) π P)
        (bernoulli_nonneg hs.1.1 _ H)) (hF _ _ _)
  intro π hπ τ _
  have h := pick_move_le distance_nonneg distance_self hs hc hm hπ
    (fun S => F (movePairs u z π) (movePairs u z τ)
      (firstSet (movePairs u z π) (movePairs u z τ) S))
    (fun _ => hF _ _ _)
  simp only [move_firstSet] at h
  exact h

end Match

end FromZero
