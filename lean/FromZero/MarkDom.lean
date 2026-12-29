-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.StepProof
public import FromZero.InsertProof
public import FromZero.DiscountCover
public import FromZero.TailHoles
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

section

variable {A : Type} [Fintype A] [DecidableEq A]
    {W : Weights A} {X B : Config A} {R : Rule A}
    {dist : A → A → ℝ} {r : ℕ} {C : ℝ}

/-- Relabeling a matching preserves the mark indicator at the
corresponding site. -/
lemma moveSite_mem_marks (X : Config A) (u : Defect A) (z : A)
    (π : Pairs A) (x : A) :
    moveSite u z false x ∈ marks (X.image (move u z)) (movePairs u z π) ↔
      x ∈ marks X π := by
  rw [marks_move]
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    have hyx : y = x := moveSite_injective u z false he
    exact hyx ▸ hy
  · exact fun hx => Finset.mem_image_of_mem (moveSite u z false) hx

lemma markProb_nonnegative (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (X : Config A) (x : A) :
    0 ≤ markProb W X x :=
  mean_nonnegative W X (fun π => (weight_pos W hw hs X false π).le)
    (fun π => ind (x ∈ marks X π)) (fun _ => ind_nonnegative _)

/-- An upper bound on the density of the relabeled matching law
gives the same upper bound on each transported mark probability. -/
lemma markProb_le_of_move_ratio {u : Defect A} {z : A} {w : Pairs A → ℝ}
    (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hr : LocalRatio W X B false C w)
    (he : ∀ g : Pairs A → ℝ,
      mean W (X.image (move u z)) false g =
        mean W X false (fun π => w π * g (movePairs u z π)))
    (x : A) :
    markProb W (X.image (move u z)) (moveSite u z false x) ≤
      C * markProb W X x := by
  unfold markProb
  rw [he,← mean_pull]
  refine mean_mono_valid W hw hs ha false fun π hπ => ?_
  simp only [moveSite_mem_marks]
  exact mul_le_mul_of_nonneg_right (hr.2.1 π hπ).2 (ind_nonnegative _)

omit [Fintype A] in
/-- The two endpoints of a near move have comparable single seed
rates. The same comparison holds at every site under the swap,
including the destination of the move. -/
lemma moved_single_comparable {s : Seeds A} {n : ℕ} {κ : ℝ}
    {u : Defect A} {z : A}
    (hn : ∀ x y, 0 ≤ dist x y) (hcomm : ∀ x y, dist x y = dist y x)
    (hc : 0 < C) (hs : s.good n r dist C κ)
    (hm : nearMove dist r X u z) (b : Bool) (x : A) :
    Comparable (max 1 (C * (1+(r:ℝ))^(2*n+2)))
      (s.single x) (s.single (moveSite u z b x)) := by
  let D := max 1 (C * (1+(r:ℝ))^(2*n+2))
  have hnear (a v : A) (hav : dist a v ≤ r) :
      s.single v ≤ D * s.single a := by
    have hp : (1+dist a v)^(2*n+2) ≤ (1+(r:ℝ))^(2*n+2) :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (hn a v))
        (add_le_add le_rfl hav) _
    have hd : C * (1+dist a v)^(2*n+2) ≤ D :=
      (mul_le_mul_of_nonneg_left hp hc.le).trans (le_max_right _ _)
    exact (hs.2.2.2.1 a v).trans
      (mul_le_mul_of_nonneg_right hd (hs.1.1 a).1)
  have he : Comparable D (s.single u.2) (s.single z) :=
    ⟨hnear z u.2 (hcomm u.2 z ▸ hm.2.2),hnear u.2 z hm.2.2⟩
  have hfix : Comparable D (s.single x) (s.single x) :=
    Comparable.refl (le_max_left _ _) (hs.1.1 x).1
  rw [moveSite_eq]
  by_cases hb : b = u.1
  · rw [ite_eq_left hb]
    by_cases hx : x = u.2
    · rw [hx,Equiv.swap_apply_left]
      exact he
    by_cases hz : x = z
    · rw [hz,Equiv.swap_apply_right]
      exact he.symm
    rw [Equiv.swap_apply_of_ne_of_ne hx hz]
    exact hfix
  rw [ite_eq_right hb]
  exact hfix

end

/-- Two-sided comparison of the mark probabilities under a near
move. The reverse estimate uses the same density bound on the
relabeled configuration. -/
lemma markProb_move_comparable {d : Dim} {L r : ℕ} [NeZero L]
    {s : Seeds (V d L)} {X : Config (V d L)}
    {u : Defect (V d L)} {z : V d L}
    (hs : s.bounded) (ha : allowed X)
    (hm : nearMove (distance (d := d)) r X u z) (x : V d L) :
    let W := law (d := d) s
    Comparable (moveConst d r ^ 2) (markProb W X x)
      (markProb W (X.image (move u z)) (moveSite u z false x)) := by
  intro W
  have hw : ∀ a b, 0 < W.w a b :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  have hf {Y : Config (V d L)} {v : Defect (V d L)} {a : V d L}
      (hY : allowed Y) (h : nearMove (distance (d := d)) r Y v a)
      (p : V d L) :
      markProb W (Y.image (move v a)) (moveSite v a false p) ≤
        moveConst d r ^ 2 * markProb W Y p := by
    obtain ⟨w,hr,he⟩ := move_ratio hs h false Y (Finset.Subset.refl _) hY
    exact markProb_le_of_move_ratio (u := v) (z := a) hw hs hY hr he p
  refine ⟨?_,hf ha hm x⟩
  have hrev := hf ((allowed_image_move u z).mpr ha)
    (nearMove_symm distance_comm hm) (moveSite u z false x)
  rw [move_swap u z,image_move_involutive,moveSite_swap u z,
    moveSite_involutive u z false x] at hrev
  exact hrev

/-- Uniform domination of the single-mark contribution in
Proposition 4.1. The seed comparison and the matching density
comparison contribute one factor each. -/
theorem moved_mark_dom (d : Dim) (r : ℕ) {C₁ : ℝ} (hc : 0 < C₁) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
    s.good d.toNat r (distance (d := d)) C₁ κ →
    ∀ (X : Config (V d L)) (u : Defect (V d L)) (z : V d L), allowed X →
      nearMove (distance (d := d)) r X u z →
    ∀ x : V d L,
      let W := law (d := d) s
      let y := moveSite u z false x
      s.single y * markProb W (X.image (move u z)) y ≤
        K * (s.single x * markProb W X x) := by
  let D := max 1 (C₁ * (1+(r:ℝ))^(2*d.toNat+2))
  have hD : 1 ≤ D := le_max_left _ _
  have hK : 1 ≤ moveConst d r ^ 2 := by
    apply one_le_pow₀
    unfold moveConst
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg r)))
  refine ⟨D * (moveConst d r ^ 2),one_le_mul_of_one_le_of_one_le hD hK,?_⟩
  intro L inst s κ hs X u z ha hm x W y
  have hw : ∀ a b, 0 < W.w a b :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  have hsingle : Comparable D (s.single x) (s.single y) :=
    moved_single_comparable distance_nonneg distance_comm hc hs hm false x
  have hprob : Comparable (moveConst d r ^ 2) (markProb W X x)
      (markProb W (X.image (move u z)) y) :=
    markProb_move_comparable hs.1 ha hm x
  exact (Comparable.mul (zero_le_one.trans hD) (sq_nonneg (moveConst d r))
    (hs.1.1 x).1 (hs.1.1 y).1
    (markProb_nonnegative hw hs.1 X x)
    (markProb_nonnegative hw hs.1 (X.image (move u z)) y)
    hsingle hprob).2

end Match

end FromZero
