-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Changes
public import FromZero.Partition
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-! ## Elementary comparability and finite-product helpers -/

lemma Comparable.refl {C x : ℝ} (hC : 1 ≤ C) (hx : 0 ≤ x) : Comparable C x x := by
  have h : x ≤ C * x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hx
  exact ⟨h, h⟩

lemma Comparable.symm {C x y : ℝ} (h : Comparable C x y) : Comparable C y x :=
  ⟨h.2, h.1⟩

lemma comparable_comm {C x y : ℝ} : Comparable C x y ↔ Comparable C y x :=
  ⟨Comparable.symm, Comparable.symm⟩

lemma Comparable.mono {C₁ C₂ x y : ℝ} (hC : C₁ ≤ C₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Comparable C₁ x y) : Comparable C₂ x y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hC hy),
   h.2.trans (mul_le_mul_of_nonneg_right hC hx)⟩

lemma Comparable.mul {C₁ C₂ x₁ y₁ x₂ y₂ : ℝ} (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂)
    (h₁ : Comparable C₁ x₁ y₁) (h₂ : Comparable C₂ x₂ y₂) :
    Comparable (C₁ * C₂) (x₁ * x₂) (y₁ * y₂) := by
  refine ⟨?_, ?_⟩
  · calc x₁ * x₂ ≤ (C₁ * y₁) * (C₂ * y₂) := mul_le_mul h₁.1 h₂.1 hx₂ (mul_nonneg hC₁ hy₁)
      _ = (C₁ * C₂) * (y₁ * y₂) := by ring
  · calc y₁ * y₂ ≤ (C₁ * x₁) * (C₂ * x₂) := mul_le_mul h₁.2 h₂.2 hy₂ (mul_nonneg hC₁ hx₁)
      _ = (C₁ * C₂) * (x₁ * x₂) := by ring

lemma Comparable.lower_upper {C x y : ℝ} (hC : 0 < C) (h : Comparable C x y) :
    C⁻¹ * x ≤ y ∧ y ≤ C * x :=
  ⟨(inv_mul_le_iff₀ hC).mpr h.1, h.2⟩

/-- If two products over a finite set differ in at most one index and at every
index `f x ≤ c * g x` with `1 ≤ c` and `0 ≤ g x`, then the whole product changes
at most by the single factor `c`. -/
lemma prod_le_mul_prod_of_atMostOne {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) {c : ℝ} (hc : 1 ≤ c)
    (hg : ∀ x ∈ s, 0 ≤ g x)
    (hone : ∀ x ∈ s, ∀ y ∈ s, f x ≠ g x → f y ≠ g y → x = y)
    (hbound : ∀ x ∈ s, f x ≤ c * g x) :
    (∏ x ∈ s, f x) ≤ c * ∏ x ∈ s, g x := by
  by_cases hex : ∃ a ∈ s, f a ≠ g a
  · obtain ⟨a, ha, hne⟩ := hex
    have heq : ∏ x ∈ s.erase a, f x = ∏ x ∈ s.erase a, g x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      by_contra hfx
      exact (Finset.mem_erase.mp hx).1 (hone x (Finset.mem_erase.mp hx).2 a ha hfx hne)
    have hgnn : 0 ≤ ∏ x ∈ s.erase a, g x :=
      Finset.prod_nonneg fun x hx => hg x (Finset.mem_erase.mp hx).2
    rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase s g ha, heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound a ha) hgnn
  · push Not at hex
    rw [Finset.prod_congr rfl hex]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg hg)

/-! ## Torus Euclidean geometry and kernel comparison -/

/-- One-dimensional shortest cyclic distance to `0` on `ℤ / Lℤ`. -/
def torusNorm1D {L : ℕ} (a : ZMod L) : ℕ :=
  min a.val (L - a.val)

lemma torusNorm1D_zero (L : ℕ) : torusNorm1D (0 : ZMod L) = 0 := by
  simp [torusNorm1D]

lemma torusNorm1D_neg {L : ℕ} [NeZero L] (a : ZMod L) :
    torusNorm1D (-a) = torusNorm1D a := by
  unfold torusNorm1D
  rw [ZMod.neg_val]
  split_ifs with h
  · subst h; simp
  · have hlt := ZMod.val_lt a
    omega

lemma torusNorm1D_add_le {L : ℕ} [NeZero L] (a b : ZMod L) :
    torusNorm1D (a + b) ≤ torusNorm1D a + torusNorm1D b := by
  unfold torusNorm1D
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  by_cases h : a.val + b.val < L
  · rw [ZMod.val_add_of_lt h]; omega
  · rw [ZMod.val_add_of_le (Nat.le_of_not_lt h)]; omega

private lemma euclidean_norm_eq_sqrt {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ =
      Real.sqrt (∑ j : Fin n, (v j) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖v j‖ ^ 2 = (v j) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

lemma torusDist_nonneg {n L : ℕ} (y : Site n L) : 0 ≤ torusDist y :=
  Real.sqrt_nonneg _

lemma torusDist_zero {n L : ℕ} : torusDist (0 : Site n L) = 0 := by
  simp [torusDist]

lemma torusDist_neg {n L : ℕ} [NeZero L] (y : Site n L) :
    torusDist (-y) = torusDist y := by
  unfold torusDist
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : min ((-y) j).val (L - ((-y) j).val) = min (y j).val (L - (y j).val) :=
    torusNorm1D_neg (y j)
  rw [h]

/-- Exact Euclidean triangle inequality on `(ℤ / Lℤ)^n`. -/
lemma torusDist_add_le {n L : ℕ} [NeZero L] (u v : Site n L) :
    torusDist (u + v) ≤ torusDist u + torusDist v := by
  let fu : Fin n → ℝ := fun j => (torusNorm1D (u j) : ℝ)
  let fv : Fin n → ℝ := fun j => (torusNorm1D (v j) : ℝ)
  let Uv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fu
  let Vv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fv
  have hU : ‖Uv‖ = torusDist u := euclidean_norm_eq_sqrt fu
  have hV : ‖Vv‖ = torusDist v := euclidean_norm_eq_sqrt fv
  have hUV : ‖Uv + Vv‖ = Real.sqrt (∑ j : Fin n, (fu j + fv j) ^ 2) :=
    euclidean_norm_eq_sqrt (fun j => fu j + fv j)
  have hle : torusDist (u + v) ≤ Real.sqrt (∑ j : Fin n, (fu j + fv j) ^ 2) := by
    unfold torusDist
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ => ?_
    have h1d : ((min ((u + v) j).val (L - ((u + v) j).val) : ℕ) : ℝ) ≤ fu j + fv j := by
      change (torusNorm1D (u j + v j) : ℝ) ≤ (torusNorm1D (u j) : ℝ) + (torusNorm1D (v j) : ℝ)
      exact_mod_cast torusNorm1D_add_le (u j) (v j)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1d 2
  calc torusDist (u + v) ≤ Real.sqrt (∑ j : Fin n, (fu j + fv j) ^ 2) := hle
    _ = ‖Uv + Vv‖ := hUV.symm
    _ ≤ ‖Uv‖ + ‖Vv‖ := norm_add_le Uv Vv
    _ = torusDist u + torusDist v := by rw [hU, hV]

theorem distance_nonneg {d : Dim} {L : ℕ} [NeZero L] (x y : V d L) :
    0 ≤ distance (d := d) x y :=
  torusDist_nonneg _

theorem distance_self {d : Dim} {L : ℕ} [NeZero L] (x : V d L) :
    distance (d := d) x x = 0 := by
  unfold distance
  rw [sub_self, torusDist_zero]

theorem distance_comm {d : Dim} {L : ℕ} [NeZero L] (x y : V d L) :
    distance (d := d) x y = distance (d := d) y x := by
  unfold distance
  rw [← neg_sub y x, torusDist_neg]

theorem distance_triangle {d : Dim} {L : ℕ} [NeZero L] (x y z : V d L) :
    distance (d := d) x z ≤ distance (d := d) x y + distance (d := d) y z := by
  unfold distance
  simpa only [sub_add_sub_cancel] using torusDist_add_le (x - y) (y - z)

section KernelAndSeeds

variable {A : Type}

lemma kernel_symm {n : ℕ} {dist : A → A → ℝ} (hcomm : ∀ x y, dist x y = dist y x)
    (x y : A) : kernel n dist x y = kernel n dist y x := by
  unfold kernel
  rw [hcomm x y]

lemma kernel_le_of_dist_le {n : ℕ} {dist : A → A → ℝ}
    (hnn : ∀ x y, 0 ≤ dist x y)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {R : ℝ} (hR : 0 ≤ R) {x y z : A} (hyz : dist y z ≤ R) :
    kernel n dist x y ≤ (1 + R) ^ (3 * n + 3) * kernel n dist x z := by
  have hxy : 0 ≤ dist x y := hnn x y
  have hxz : 0 ≤ dist x z := hnn x z
  have h1 : 1 + dist x z ≤ (1 + R) * (1 + dist x y) := by
    have hmul : 0 ≤ R * dist x y := mul_nonneg hR hxy
    have hring : (1 + R) * (1 + dist x y) = 1 + dist x y + R + R * dist x y := by ring
    linarith only [htri x y z, hyz, hmul, hring]
  have hpow : (1 + dist x z) ^ (3 * n + 3) ≤
      (1 + R) ^ (3 * n + 3) * (1 + dist x y) ^ (3 * n + 3) := by
    calc (1 + dist x z) ^ (3 * n + 3)
        ≤ ((1 + R) * (1 + dist x y)) ^ (3 * n + 3) :=
          pow_le_pow_left₀ (by linarith) h1 _
      _ = (1 + R) ^ (3 * n + 3) * (1 + dist x y) ^ (3 * n + 3) := mul_pow _ _ _
  have hPy : 0 < (1 + dist x y) ^ (3 * n + 3) := pow_pos (by linarith) _
  have hPz : 0 < (1 + dist x z) ^ (3 * n + 3) := pow_pos (by linarith) _
  unfold kernel
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hPy hPz, one_mul]
  exact hpow

lemma kernel_comparable_right {n : ℕ} {dist : A → A → ℝ}
    (hnn : ∀ x y, 0 ≤ dist x y)
    (hcomm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {R : ℝ} (hR : 0 ≤ R) {y z : A} (hyz : dist y z ≤ R) (x : A) :
    Comparable ((1 + R) ^ (3 * n + 3)) (kernel n dist x y) (kernel n dist x z) :=
  ⟨kernel_le_of_dist_le hnn htri hR hyz,
   kernel_le_of_dist_le hnn htri hR (hcomm y z ▸ hyz)⟩

lemma kernel_comparable_left {n : ℕ} {dist : A → A → ℝ}
    (hnn : ∀ x y, 0 ≤ dist x y)
    (hcomm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {R : ℝ} (hR : 0 ≤ R) {u₂ z : A} (huz : dist u₂ z ≤ R) (y : A) :
    Comparable ((1 + R) ^ (3 * n + 3)) (kernel n dist u₂ y) (kernel n dist z y) := by
  rw [kernel_symm hcomm u₂ y, kernel_symm hcomm z y]
  exact kernel_comparable_right hnn hcomm htri hR huz y

lemma seed_pair_factor_nonneg {W : Weights A} (hs : W.seed.bounded) (t : Bool) (x y : A) :
    0 ≤ (if t then 1 - W.seed.pair x y else 1) := by
  cases t
  · norm_num
  · simp only [ ↓reduceIte]
    linarith [(hs.2 x y).2]

lemma seed_pair_factor_le_two_mul {W : Weights A} (hs : W.seed.bounded) (t : Bool)
    (x₁ y₁ x₂ y₂ : A) :
    (if t then 1 - W.seed.pair x₁ y₁ else 1) ≤
      2 * (if t then 1 - W.seed.pair x₂ y₂ else 1) := by
  cases t
  · norm_num
  · simp only [↓reduceIte]
    linarith [(hs.2 x₁ y₁).1, (hs.2 x₂ y₂).2]

lemma seed_single_factor_nonneg {W : Weights A} (hs : W.seed.bounded) (t : Bool) (x : A) :
    0 ≤ (if t then 1 - W.seed.single x else 1) := by
  cases t
  · norm_num
  · simp only [↓reduceIte]
    linarith [(hs.1 x).2]

lemma seed_single_factor_le_two_mul {W : Weights A} (hs : W.seed.bounded) (t : Bool)
    (x₁ x₂ : A) :
    (if t then 1 - W.seed.single x₁ else 1) ≤
      2 * (if t then 1 - W.seed.single x₂ else 1) := by
  cases t
  · norm_num
  · simp only [↓reduceIte]
    linarith [(hs.1 x₁).1, (hs.1 x₂).2]

end KernelAndSeeds

/-! ## Move involutions and the matching bijection -/

section MoveInvolutions

variable {A : Type} [DecidableEq A]

/-- Site-level action of `move u z` on species `b`. -/
def moveSite (u : Defect A) (z : A) (b : Bool) (x : A) : A :=
  (move u z (b, x)).2

/-- Pair-level action of `move u z`. -/
def movePair (u : Defect A) (z : A) (p : A × A) : A × A :=
  (moveSite u z false p.1, moveSite u z true p.2)

lemma moveSite_eq (u : Defect A) (z : A) (b : Bool) (x : A) :
    moveSite u z b x = if b = u.1 then Equiv.swap u.2 z x else x :=
  rfl

lemma moveSite_involutive (u : Defect A) (z : A) (b : Bool) :
    Function.Involutive (moveSite u z b) := by
  intro x
  simp only [moveSite_eq]
  split_ifs <;> simp

lemma moveSite_injective (u : Defect A) (z : A) (b : Bool) :
    Function.Injective (moveSite u z b) :=
  (moveSite_involutive u z b).injective

lemma moveSite_swap (u : Defect A) (z : A) :
    moveSite (u.1, z) u.2 = moveSite u z := by
  ext b x
  simp [moveSite_eq, Equiv.swap_comm]

lemma move_involutive (u : Defect A) (z : A) :
    Function.Involutive (move u z) := by
  intro ⟨b, x⟩
  exact Prod.ext rfl (moveSite_involutive u z b x)

lemma move_injective (u : Defect A) (z : A) :
    Function.Injective (move u z) :=
  (move_involutive u z).injective

lemma move_self (u : Defect A) (z : A) :
    move u z u = (u.1, z) := by
  rcases u with ⟨b, x⟩
  simp [move]

lemma move_target (u : Defect A) (z : A) :
    move u z (u.1, z) = u := by
  rcases u with ⟨b, x⟩
  simp [move]

lemma move_swap (u : Defect A) (z : A) :
    move (u.1, z) u.2 = move u z := by
  ext ⟨b, x⟩ <;> simp [move, Equiv.swap_comm]

lemma image_move_involutive (X : Config A) (u : Defect A) (z : A) :
    (X.image (move u z)).image (move u z) = X := by
  rw [Finset.image_image,
    show (move u z ∘ move u z) = id from funext (move_involutive u z),
    Finset.image_id]

lemma mem_image_move {X : Config A} {u : Defect A} {z : A} {v : Defect A} :
    v ∈ X.image (move u z) ↔ move u z v ∈ X := by
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    simpa only [move_involutive u z w] using hw
  · intro hv
    exact Finset.mem_image.mpr ⟨move u z v, hv, move_involutive u z v⟩

lemma not_mem_image_move_self {X : Config A} {u : Defect A} {z : A}
    (hz : (u.1, z) ∉ X) : u ∉ X.image (move u z) := by
  rw [mem_image_move, move_self]
  exact hz

lemma nearMove_symm {dist : A → A → ℝ} (hcomm : ∀ x y, dist x y = dist y x)
    {r : ℕ} {X : Config A} {u : Defect A} {z : A}
    (hm : nearMove dist r X u z) :
    nearMove dist r (X.image (move u z)) (u.1, z) u.2 :=
  ⟨by rw [mem_image_move, move_target]; exact hm.1,
   not_mem_image_move_self hm.2.1,
   hcomm u.2 z ▸ hm.2.2⟩

lemma movePair_involutive (u : Defect A) (z : A) :
    Function.Involutive (movePair u z) := by
  intro ⟨x, y⟩
  exact Prod.ext (moveSite_involutive u z false x) (moveSite_involutive u z true y)

lemma movePair_injective (u : Defect A) (z : A) :
    Function.Injective (movePair u z) :=
  (movePair_involutive u z).injective

lemma movePairs_eq_image (u : Defect A) (z : A) (π : Pairs A) :
    movePairs u z π = π.image (movePair u z) :=
  rfl

lemma movePairs_involutive (u : Defect A) (z : A) :
    Function.Involutive (movePairs u z) := by
  intro π
  rw [movePairs_eq_image, movePairs_eq_image, Finset.image_image,
    show (movePair u z ∘ movePair u z) = id from funext (movePair_involutive u z),
    Finset.image_id]

lemma movePairs_injective (u : Defect A) (z : A) :
    Function.Injective (movePairs u z) :=
  (movePairs_involutive u z).injective

lemma movePairs_swap (u : Defect A) (z : A) :
    movePairs (u.1, z) u.2 = movePairs u z := by
  ext π p
  simp only [movePairs, move_swap]

lemma image_fst_movePairs (u : Defect A) (z : A) (π : Pairs A) :
    (movePairs u z π).image Prod.fst = (π.image Prod.fst).image (moveSite u z false) := by
  rw [movePairs_eq_image, Finset.image_image, Finset.image_image]
  rfl

lemma image_snd_movePairs (u : Defect A) (z : A) (π : Pairs A) :
    (movePairs u z π).image Prod.snd = (π.image Prod.snd).image (moveSite u z true) := by
  rw [movePairs_eq_image, Finset.image_image, Finset.image_image]
  rfl

end MoveInvolutions

section MatchingBijectionAndWeights

variable {A : Type} [Fintype A] [DecidableEq A]

lemma holes_image_move (X : Config A) (u : Defect A) (z : A) :
    holes (X.image (move u z)) = (holes X).image (moveSite u z false) := by
  ext x
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, mem_image_move]
  rw [Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    exact ⟨moveSite u z false x, hx, moveSite_involutive u z false x⟩
  · rintro ⟨y, hy, rfl⟩
    have h : move u z (false, moveSite u z false y) = (false, y) :=
      move_involutive u z (false, y)
    rwa [h]

lemma doubles_image_move (X : Config A) (u : Defect A) (z : A) :
    doubles (X.image (move u z)) = (doubles X).image (moveSite u z true) := by
  ext x
  simp only [doubles, Finset.mem_filter, Finset.mem_univ, true_and, mem_image_move]
  rw [Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    exact ⟨moveSite u z true x, hx, moveSite_involutive u z true x⟩
  · rintro ⟨y, hy, rfl⟩
    have h : move u z (true, moveSite u z true y) = (true, y) :=
      move_involutive u z (true, y)
    rwa [h]

lemma holes_card_move (X : Config A) (u : Defect A) (z : A) :
    (holes (X.image (move u z))).card = (holes X).card := by
  rw [holes_image_move, Finset.card_image_of_injective _ (moveSite_injective u z false)]

lemma doubles_card_move (X : Config A) (u : Defect A) (z : A) :
    (doubles (X.image (move u z))).card = (doubles X).card := by
  rw [doubles_image_move, Finset.card_image_of_injective _ (moveSite_injective u z true)]

lemma allowed_image_move {X : Config A} (u : Defect A) (z : A) :
    allowed (X.image (move u z)) ↔ allowed X := by
  simp only [allowed, holes_card_move, doubles_card_move]

lemma marks_move (X : Config A) (u : Defect A) (z : A) (π : Pairs A) :
    marks (X.image (move u z)) (movePairs u z π) =
      (marks X π).image (moveSite u z false) := by
  rw [marks, holes_image_move, image_fst_movePairs,
    ← Finset.image_sdiff _ _ (moveSite_injective u z false), marks]

lemma valid_move_of_valid {X : Config A} {π : Pairs A} (u : Defect A) (z : A)
    (h : Valid X π) : Valid (X.image (move u z)) (movePairs u z π) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [image_snd_movePairs, h.1, doubles_image_move]
  · rw [image_fst_movePairs, holes_image_move]
    exact Finset.image_subset_image h.2.1
  · intro p' hp' q' hq' he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show p' ∈ π.image (movePair u z) from hp')
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (show q' ∈ π.image (movePair u z) from hq')
    exact congrArg (movePair u z) (h.2.2.1 hp hq (moveSite_injective u z true he))
  · intro p' hp' q' hq' he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show p' ∈ π.image (movePair u z) from hp')
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (show q' ∈ π.image (movePair u z) from hq')
    exact congrArg (movePair u z) (h.2.2.2 hp hq (moveSite_injective u z false he))

theorem valid_move_iff {X : Config A} {π : Pairs A} (u : Defect A) (z : A) :
    Valid (X.image (move u z)) (movePairs u z π) ↔ Valid X π :=
  ⟨fun h => by simpa only [image_move_involutive, movePairs_involutive u z _] using
      valid_move_of_valid u z h,
   valid_move_of_valid u z⟩

theorem mem_matchings_move_iff {X : Config A} {π : Pairs A} (u : Defect A) (z : A) :
    movePairs u z π ∈ matchings (X.image (move u z)) ↔ π ∈ matchings X := by
  simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and, valid_move_iff]

/-- `movePairs u z` maps `matchings X` bijectively onto `matchings (X.image (move u z))`. -/
theorem matchings_image_movePairs (X : Config A) (u : Defect A) (z : A) :
    (matchings X).image (movePairs u z) = matchings (X.image (move u z)) := by
  ext τ
  constructor
  · intro hτ
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hτ
    exact (mem_matchings_move_iff u z).mpr hπ
  · intro hτ
    refine Finset.mem_image.mpr ⟨movePairs u z τ, ?_, movePairs_involutive u z τ⟩
    exact (mem_matchings_move_iff u z).mp (by simpa only [movePairs_involutive u z _] using hτ)

/-- Explicit involutive bijection between `matchings X` and `matchings (X.image (move u z))`. -/
def matchingsMoveEquiv (X : Config A) (u : Defect A) (z : A) :
    ↥(matchings X) ≃ ↥(matchings (X.image (move u z))) where
  toFun π := ⟨movePairs u z π.1, (mem_matchings_move_iff u z).mpr π.2⟩
  invFun τ := ⟨movePairs u z τ.1,
    (mem_matchings_move_iff u z).mp (by simpa only [movePairs_involutive u z _] using τ.2)⟩
  left_inv π := Subtype.ext (movePairs_involutive u z π.1)
  right_inv τ := Subtype.ext (movePairs_involutive u z τ.1)

/-! ## Uniform weight factors and partition comparisons -/

lemma weight_nonneg (W : Weights A) (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    (X : Config A) (t : Bool) (π : Pairs A) : 0 ≤ weight W X t π :=
  mul_nonneg
    (Finset.prod_nonneg fun p _ => mul_nonneg (hw p.1 p.2) (seed_pair_factor_nonneg hs t p.1 p.2))
    (Finset.prod_nonneg fun x _ => seed_single_factor_nonneg hs t x)

lemma partition_nonneg (W : Weights A) (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    (X : Config A) (t : Bool) : 0 ≤ partition W X t :=
  Finset.sum_nonneg fun π _ => weight_nonneg W hw hs X t π

lemma weight_move_eq (W : Weights A) (X : Config A) (u : Defect A) (z : A)
    (t : Bool) (π : Pairs A) :
    weight W (X.image (move u z)) t (movePairs u z π) =
      (∏ p ∈ π, W.w (moveSite u z false p.1) (moveSite u z true p.2) *
        (if t then 1 - W.seed.pair (moveSite u z false p.1) (moveSite u z true p.2) else 1)) *
      ∏ x ∈ marks X π, if t then 1 - W.seed.single (moveSite u z false x) else 1 := by
  unfold weight
  rw [marks_move, movePairs_eq_image,
    Finset.prod_image (movePair_injective u z).injOn,
    Finset.prod_image (moveSite_injective u z false).injOn]
  rfl

/-- Partition function identity along the matching bijection. -/
theorem partition_move_eq (W : Weights A) (X : Config A) (u : Defect A) (z : A) (t : Bool) :
    partition W (X.image (move u z)) t =
      ∑ π ∈ matchings X, weight W (X.image (move u z)) t (movePairs u z π) := by
  unfold partition
  rw [← matchings_image_movePairs, Finset.sum_image (movePairs_injective u z).injOn]

/-- One-sided weight comparison under a move to a vacant site of the same species:
at most one mark or one pair changes, so the weight changes at most by `2 * K`. -/
lemma weight_le_move (W : Weights A) (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    {K : ℝ} (hK : 1 ≤ K) {X : Config A} {u : Defect A} {z : A}
    (hz : (u.1, z) ∉ X)
    (hw_move : ∀ x y, Comparable K (W.w u.2 y) (W.w z y) ∧ Comparable K (W.w x u.2) (W.w x z))
    (t : Bool) {π : Pairs A} (hπ : π ∈ matchings X) :
    weight W X t π ≤ (2 * K) * weight W (X.image (move u z)) t (movePairs u z π) := by
  have hv : Valid X π := (Finset.mem_filter.mp hπ).2
  rw [weight_move_eq]
  unfold weight
  let fp : A × A → ℝ := fun p =>
    W.w p.1 p.2 * (if t then 1 - W.seed.pair p.1 p.2 else 1)
  let gp : A × A → ℝ := fun p =>
    W.w (moveSite u z false p.1) (moveSite u z true p.2) *
      (if t then 1 - W.seed.pair (moveSite u z false p.1) (moveSite u z true p.2) else 1)
  let fm : A → ℝ := fun x => if t then 1 - W.seed.single x else 1
  let gm : A → ℝ := fun x => if t then 1 - W.seed.single (moveSite u z false x) else 1
  change (∏ p ∈ π, fp p) * (∏ x ∈ marks X π, fm x) ≤
    (2 * K) * ((∏ p ∈ π, gp p) * (∏ x ∈ marks X π, gm x))
  have hgp_nn : ∀ p ∈ π, 0 ≤ gp p := fun p _ =>
    mul_nonneg (hw _ _) (seed_pair_factor_nonneg hs t _ _)
  have hgm_nn : ∀ x ∈ marks X π, 0 ≤ gm x := fun x _ =>
    seed_single_factor_nonneg hs t _
  have hole_ne_z : u.1 = false → ∀ x ∈ holes X, x ≠ z := by
    intro hu1 x hx hxz
    subst hxz
    have hmem : (false, x) ∈ X := (Finset.mem_filter.mp hx).2
    rw [← hu1] at hmem
    exact hz hmem
  have double_ne_z : u.1 = true → ∀ y ∈ doubles X, y ≠ z := by
    intro hu1 y hy hyz
    subst hyz
    have hmem : (true, y) ∈ X := (Finset.mem_filter.mp hy).2
    rw [← hu1] at hmem
    exact hz hmem
  by_cases hmark : u.1 = false ∧ u.2 ∈ marks X π
  · rcases hmark with ⟨hu1, hu2m⟩
    have hpair_eq : ∏ p ∈ π, fp p = ∏ p ∈ π, gp p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1_hole : p.1 ∈ holes X := hv.2.1 (Finset.mem_image_of_mem Prod.fst hp)
      have hp1_ne_u : p.1 ≠ u.2 := by
        intro heq
        have hmem : u.2 ∈ π.image Prod.fst := heq ▸ Finset.mem_image_of_mem Prod.fst hp
        exact (Finset.mem_sdiff.mp hu2m).2 hmem
      have hp1_ne_z : p.1 ≠ z := hole_ne_z hu1 p.1 hp1_hole
      have hs1 : moveSite u z false p.1 = p.1 := by
        simp only [moveSite_eq, hu1, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne hp1_ne_u hp1_ne_z
      have hs2 : moveSite u z true p.2 = p.2 := by
        simp [moveSite_eq, hu1]
      dsimp only [fp, gp]
      rw [hs1, hs2]
    have hmark_le : (∏ x ∈ marks X π, fm x) ≤ (2 * K) * (∏ x ∈ marks X π, gm x) := by
      have h2 : (∏ x ∈ marks X π, fm x) ≤ 2 * (∏ x ∈ marks X π, gm x) := by
        refine prod_le_mul_prod_of_atMostOne (marks X π) fm gm (by norm_num) hgm_nn ?_ ?_
        · intro x hx y hy hfx hfy
          have hxu : x = u.2 := by
            by_contra hne
            have hxz : x ≠ z := hole_ne_z hu1 x (Finset.mem_sdiff.mp hx).1
            have hsx : moveSite u z false x = x := by
              simp only [moveSite_eq, hu1, ↓reduceIte]
              exact Equiv.swap_apply_of_ne_of_ne hne hxz
            apply hfx
            dsimp only [fm, gm]
            rw [hsx]
          have hyu : y = u.2 := by
            by_contra hne
            have hyz : y ≠ z := hole_ne_z hu1 y (Finset.mem_sdiff.mp hy).1
            have hsy : moveSite u z false y = y := by
              simp only [moveSite_eq, hu1, ↓reduceIte]
              exact Equiv.swap_apply_of_ne_of_ne hne hyz
            apply hfy
            dsimp only [fm, gm]
            rw [hsy]
          exact hxu.trans hyu.symm
        · intro x _
          exact seed_single_factor_le_two_mul hs t x (moveSite u z false x)
      have h2K : (2 : ℝ) ≤ 2 * K := by linarith
      exact h2.trans (mul_le_mul_of_nonneg_right h2K (Finset.prod_nonneg hgm_nn))
    rw [hpair_eq, mul_left_comm (2 * K)]
    exact mul_le_mul_of_nonneg_left hmark_le (Finset.prod_nonneg hgp_nn)
  · have hmark_eq : ∏ x ∈ marks X π, fm x = ∏ x ∈ marks X π, gm x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hsx : moveSite u z false x = x := by
        rcases Bool.dichotomy u.1 with hu1 | hu1
        · have hxu : x ≠ u.2 := by
            intro heq
            exact hmark ⟨hu1, heq ▸ hx⟩
          have hxz : x ≠ z := hole_ne_z hu1 x (Finset.mem_sdiff.mp hx).1
          simp only [moveSite_eq, hu1, ↓reduceIte]
          exact Equiv.swap_apply_of_ne_of_ne hxu hxz
        · simp [moveSite_eq, hu1]
      dsimp only [fm, gm]
      rw [hsx]
    have hpair_le : (∏ p ∈ π, fp p) ≤ (2 * K) * (∏ p ∈ π, gp p) := by
      refine prod_le_mul_prod_of_atMostOne π fp gp (by linarith) hgp_nn ?_ ?_
      · intro p hp q hq hfp hfq
        rcases Bool.dichotomy u.1 with hu1 | hu1
        · have hp1 : p.1 = u.2 := by
            by_contra hne
            have hpz : p.1 ≠ z := hole_ne_z hu1 p.1 (hv.2.1 (Finset.mem_image_of_mem Prod.fst hp))
            have hs1 : moveSite u z false p.1 = p.1 := by
              simp only [moveSite_eq, hu1, ↓reduceIte]
              exact Equiv.swap_apply_of_ne_of_ne hne hpz
            have hs2 : moveSite u z true p.2 = p.2 := by simp [moveSite_eq, hu1]
            apply hfp
            dsimp only [fp, gp]; rw [hs1, hs2]
          have hq1 : q.1 = u.2 := by
            by_contra hne
            have hqz : q.1 ≠ z := hole_ne_z hu1 q.1 (hv.2.1 (Finset.mem_image_of_mem Prod.fst hq))
            have hs1 : moveSite u z false q.1 = q.1 := by
              simp only [moveSite_eq, hu1, ↓reduceIte]
              exact Equiv.swap_apply_of_ne_of_ne hne hqz
            have hs2 : moveSite u z true q.2 = q.2 := by simp [moveSite_eq, hu1]
            apply hfq
            dsimp only [fp, gp]; rw [hs1, hs2]
          exact hv.2.2.2 hp hq (hp1.trans hq1.symm)
        · have hp2 : p.2 = u.2 := by
            by_contra hne
            have hpz : p.2 ≠ z :=
              double_ne_z hu1 p.2 (hv.1 ▸ Finset.mem_image_of_mem Prod.snd hp)
            have hs1 : moveSite u z false p.1 = p.1 := by simp [moveSite_eq, hu1]
            have hs2 : moveSite u z true p.2 = p.2 := by
              simp only [moveSite_eq, hu1, ↓reduceIte]
              exact Equiv.swap_apply_of_ne_of_ne hne hpz
            apply hfp
            dsimp only [fp, gp]; rw [hs1, hs2]
          have hq2 : q.2 = u.2 := by
            by_contra hne
            have hqz : q.2 ≠ z :=
              double_ne_z hu1 q.2 (hv.1 ▸ Finset.mem_image_of_mem Prod.snd hq)
            have hs1 : moveSite u z false q.1 = q.1 := by simp [moveSite_eq, hu1]
            have hs2 : moveSite u z true q.2 = q.2 := by
              simp only [moveSite_eq, hu1, ↓reduceIte]
              exact Equiv.swap_apply_of_ne_of_ne hne hqz
            apply hfq
            dsimp only [fp, gp]; rw [hs1, hs2]
          exact hv.2.2.1 hp hq (hp2.trans hq2.symm)
      · intro p hp
        have hw_le : W.w p.1 p.2 ≤ K * W.w (moveSite u z false p.1) (moveSite u z true p.2) := by
          rcases Bool.dichotomy u.1 with hu1 | hu1
          · have hs2 : moveSite u z true p.2 = p.2 := by simp [moveSite_eq, hu1]
            rw [hs2]
            by_cases hpu : p.1 = u.2
            · rw [hpu]
              have hs1 : moveSite u z false u.2 = z := by simp [moveSite_eq, hu1]
              rw [hs1]
              exact (hw_move u.2 p.2).1.1
            · have hpz : p.1 ≠ z :=
                hole_ne_z hu1 p.1 (hv.2.1 (Finset.mem_image_of_mem Prod.fst hp))
              have hs1 : moveSite u z false p.1 = p.1 := by
                simp only [moveSite_eq, hu1, ↓reduceIte]
                exact Equiv.swap_apply_of_ne_of_ne hpu hpz
              rw [hs1]
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (hw p.1 p.2)
          · have hs1 : moveSite u z false p.1 = p.1 := by simp [moveSite_eq, hu1]
            rw [hs1]
            by_cases hpu : p.2 = u.2
            · rw [hpu]
              have hs2 : moveSite u z true u.2 = z := by simp [moveSite_eq, hu1]
              rw [hs2]
              exact (hw_move p.1 u.2).2.1
            · have hpz : p.2 ≠ z :=
                double_ne_z hu1 p.2 (hv.1 ▸ Finset.mem_image_of_mem Prod.snd hp)
              have hs2 : moveSite u z true p.2 = p.2 := by
                simp only [moveSite_eq, hu1, ↓reduceIte]
                exact Equiv.swap_apply_of_ne_of_ne hpu hpz
              rw [hs2]
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (hw p.1 p.2)
        have hs_le := seed_pair_factor_le_two_mul hs t p.1 p.2
          (moveSite u z false p.1) (moveSite u z true p.2)
        have hmul := mul_le_mul hw_le hs_le
          (seed_pair_factor_nonneg hs t p.1 p.2)
          (mul_nonneg (by linarith) (hw _ _))
        dsimp only [fp, gp]
        linarith only [hmul, show (K * W.w (moveSite u z false p.1) (moveSite u z true p.2)) *
          (2 * (if t then 1 - W.seed.pair (moveSite u z false p.1) (moveSite u z true p.2)
            else 1)) = (2 * K) * gp p by dsimp only [gp]; ring]
    rw [hmark_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpair_le (Finset.prod_nonneg hgm_nn)

/-- Two-sided matching weight comparison under a move. -/
theorem weight_comparable_move (W : Weights A) (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    {K : ℝ} (hK : 1 ≤ K) {X : Config A} {u : Defect A} {z : A}
    (hz : (u.1, z) ∉ X)
    (hw_move : ∀ x y, Comparable K (W.w u.2 y) (W.w z y) ∧ Comparable K (W.w x u.2) (W.w x z))
    (t : Bool) {π : Pairs A} (hπ : π ∈ matchings X) :
    Comparable (2 * K) (weight W X t π)
      (weight W (X.image (move u z)) t (movePairs u z π)) := by
  refine ⟨weight_le_move W hw hs hK hz hw_move t hπ, ?_⟩
  have hrev := weight_le_move W hw hs hK
    (X := X.image (move u z)) (u := (u.1, z)) (z := u.2)
    (not_mem_image_move_self hz)
    (fun x y => ⟨(hw_move x y).1.symm, (hw_move x y).2.symm⟩)
    t ((mem_matchings_move_iff u z).mpr hπ)
  simpa only [move_swap, movePairs_swap, image_move_involutive, movePairs_involutive u z _] using hrev

/-- Both partition function comparisons under a move. -/
theorem partition_comparable_move (W : Weights A) (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    {K : ℝ} (hK : 1 ≤ K) {X : Config A} {u : Defect A} {z : A}
    (hz : (u.1, z) ∉ X)
    (hw_move : ∀ x y, Comparable K (W.w u.2 y) (W.w z y) ∧ Comparable K (W.w x u.2) (W.w x z))
    (t : Bool) :
    Comparable (2 * K) (partition W X t) (partition W (X.image (move u z)) t) := by
  rw [partition_move_eq]
  unfold partition
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun π hπ =>
      (weight_comparable_move W hw hs hK hz hw_move t hπ).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun π hπ =>
      (weight_comparable_move W hw hs hK hz hw_move t hπ).2

/-! ## The first conjunct of `Match.LocalBound` and uniformity in `LocalLaw` -/

/-- Exact first conjunct of `Match.LocalBound` in `FromZero/Changes.lean`. -/
abbrev MoveBound (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (C : ℝ) (X : Config A) : Prop :=
  ∀ u z, nearMove dist r X u z →
    let Y := X.image (move u z)
    ∀ t, Comparable C (partition W X t) (partition W Y t) ∧
    ∀ π ∈ matchings X, Comparable C (weight W X t π) (weight W Y t (movePairs u z π))

lemma localBound_fst {W : Weights A} {dist : A → A → ℝ} {r : ℕ} {C : ℝ} {X : Config A}
    (h : LocalBound W dist r C X) : MoveBound W dist r C X :=
  h.1

lemma MoveBound.mono {W : Weights A} (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    {dist : A → A → ℝ} {r : ℕ} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) {X : Config A}
    (h : MoveBound W dist r C₁ X) : MoveBound W dist r C₂ X := by
  intro u z hm
  dsimp only
  intro t
  obtain ⟨hp, hwt⟩ := h u z hm t
  refine ⟨hp.mono hC (partition_nonneg W hw hs X t)
      (partition_nonneg W hw hs (X.image (move u z)) t),
    fun π hπ => (hwt π hπ).mono hC (weight_nonneg W hw hs X t π)
      (weight_nonneg W hw hs (X.image (move u z)) t (movePairs u z π))⟩

/-- General move part of Lemma 3.1(a) for `kernel n dist` on any pseudo-metric space
with bounded seeds. -/
theorem move_bound_of_metric {n : ℕ} {dist : A → A → ℝ}
    (hnn : ∀ x y, 0 ≤ dist x y)
    (hcomm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {s : Seeds A} (hs : s.bounded) (r : ℕ) (X : Config A) :
    MoveBound ⟨kernel n dist, s⟩ dist r (2 * (1 + (r : ℝ)) ^ (3 * n + 3)) X := by
  let W : Weights A := ⟨kernel n dist, s⟩
  have hw : ∀ x y, 0 ≤ W.w x y := fun x y => (kernel_pos hnn x y).le
  have hK : 1 ≤ (1 + (r : ℝ)) ^ (3 * n + 3) :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  intro u z hm
  dsimp only
  intro t
  have hw_move : ∀ x y,
      Comparable ((1 + (r : ℝ)) ^ (3 * n + 3)) (W.w u.2 y) (W.w z y) ∧
      Comparable ((1 + (r : ℝ)) ^ (3 * n + 3)) (W.w x u.2) (W.w x z) :=
    fun x y =>
      ⟨kernel_comparable_left hnn hcomm htri (Nat.cast_nonneg r) hm.2.2 y,
       kernel_comparable_right hnn hcomm htri (Nat.cast_nonneg r) hm.2.2 x⟩
  exact ⟨partition_comparable_move W hw hs hK hm.2.1 hw_move t,
    fun π hπ => weight_comparable_move W hw hs hK hm.2.1 hw_move t hπ⟩

end MatchingBijectionAndWeights

/-! ## Torus specialization and `LocalLaw` uniformity -/

/-- Explicit uniform factor `2 * (1 + r)^(3d + 3)` for a move of range `r` in dimension `d`. -/
def moveConst (d : Dim) (r : ℕ) : ℝ :=
  2 * (1 + (r : ℝ)) ^ (3 * d.toNat + 3)

lemma moveConst_pos (d : Dim) (r : ℕ) : 0 < moveConst d r := by
  unfold moveConst
  positivity

lemma torus_kernel_comparable_left {d : Dim} {L : ℕ} [NeZero L] {r : ℕ}
    {u₂ z : V d L} (huz : distance (d := d) u₂ z ≤ r) (y : V d L) :
    Comparable ((1 + (r : ℝ)) ^ (3 * d.toNat + 3))
      (kernel d.toNat (distance (d := d)) u₂ y)
      (kernel d.toNat (distance (d := d)) z y) :=
  kernel_comparable_left distance_nonneg distance_comm distance_triangle
    (Nat.cast_nonneg r) huz y

lemma torus_kernel_comparable_right {d : Dim} {L : ℕ} [NeZero L] {r : ℕ}
    {u₂ z : V d L} (huz : distance (d := d) u₂ z ≤ r) (x : V d L) :
    Comparable ((1 + (r : ℝ)) ^ (3 * d.toNat + 3))
      (kernel d.toNat (distance (d := d)) x u₂)
      (kernel d.toNat (distance (d := d)) x z) :=
  kernel_comparable_right distance_nonneg distance_comm distance_triangle
    (Nat.cast_nonneg r) huz x

/-- Uniform weight comparison on the torus `(ℤ / Lℤ)^d` for both weight types,
requiring only bounded seeds. -/
theorem weight_comparable_law {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    (hs : s.bounded) {r : ℕ} {X : Config (V d L)} {u : Defect (V d L)} {z : V d L}
    (hm : nearMove (distance (d := d)) r X u z) (t : Bool)
    {π : Pairs (V d L)} (hπ : π ∈ matchings X) :
    Comparable (moveConst d r)
      (weight (law (d := d) s) X t π)
      (weight (law (d := d) s) (X.image (move u z)) t (movePairs u z π)) :=
  ((move_bound_of_metric distance_nonneg distance_comm distance_triangle hs r X) u z hm t).2 π hπ

/-- Uniform two-sided partition comparison on the torus `(ℤ / Lℤ)^d` for both weight types,
requiring only bounded seeds. -/
theorem partition_comparable_law {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    (hs : s.bounded) {r : ℕ} {X : Config (V d L)} {u : Defect (V d L)} {z : V d L}
    (hm : nearMove (distance (d := d)) r X u z) (t : Bool) :
    Comparable (moveConst d r)
      (partition (law (d := d) s) X t)
      (partition (law (d := d) s) (X.image (move u z)) t) :=
  ((move_bound_of_metric distance_nonneg distance_comm distance_triangle hs r X) u z hm t).1

/-- Explicit `c Z_θ(X) ≤ Z_θ(X') ≤ C Z_θ(X)` form of Lemma 3.1(a) on the torus. -/
theorem partition_bounds_law {d : Dim} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    (hs : s.bounded) {r : ℕ} {X : Config (V d L)} {u : Defect (V d L)} {z : V d L}
    (hm : nearMove (distance (d := d)) r X u z) (t : Bool) :
    (moveConst d r)⁻¹ * partition (law (d := d) s) X t ≤
      partition (law (d := d) s) (X.image (move u z)) t ∧
    partition (law (d := d) s) (X.image (move u z)) t ≤
      moveConst d r * partition (law (d := d) s) X t :=
  (partition_comparable_law hs hm t).lower_upper (moveConst_pos d r)

/-- The move part (first conjunct) of `Match.LocalBound` holds uniformly across all
torus sizes `L`, both weight types `t`, and all bounded seeds `s`, with explicit
constant `moveConst d r = 2 * (1 + r)^(3d + 3)`. -/
theorem move_bound_law (d : Dim) (r : ℕ) {L : ℕ} [NeZero L]
    {s : Seeds (V d L)} (hs : s.bounded) (X : Config (V d L)) :
    MoveBound (law (d := d) s) (distance (d := d)) r (moveConst d r) X :=
  move_bound_of_metric distance_nonneg distance_comm distance_triangle hs r X

/-- Monotonicity of the torus `MoveBound` in the constant `C`. -/
theorem move_bound_law_of_le {d : Dim} {r : ℕ} {C : ℝ} (hC : moveConst d r ≤ C)
    {L : ℕ} [NeZero L] {s : Seeds (V d L)} (hs : s.bounded) (X : Config (V d L)) :
    MoveBound (law (d := d) s) (distance (d := d)) r C X :=
  (move_bound_law d r hs X).mono
    (fun x y => (kernel_pos distance_nonneg x y).le) hs hC

/-- Uniformity statement for the move part (first conjunct) of `Match.LocalBound`,
matching the exact `Uniform d` signature of `Match.LocalLaw` in `Changes.lean`. -/
def LocalMoveLaw (d : Dim) : Prop :=
  Uniform d fun _ _ W r _ C => MoveBound W (distance (d := d)) r C

theorem local_move_law (d : Dim) : LocalMoveLaw d := by
  intro r _ C₁ _
  exact ⟨moveConst d r, moveConst_pos d r,
    fun L _ s _ hgood X _ => move_bound_law d r hgood.1 X⟩

end FromZero.Match
