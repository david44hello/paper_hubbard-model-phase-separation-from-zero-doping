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

private lemma splice_one_le_pow {c : ℝ} (hc : 1 ≤ c) (n : ℕ) :
    1 ≤ c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ c ^ n * c := mul_le_mul ih hc (by norm_num) (by linarith)

private def spliceKernelFactor (d : Dim) (r : ℕ) : ℝ :=
  (2 : ℝ) ^ (3 * d.toNat + 3) *
    ((1 + (r : ℝ)) ^ (3 * d.toNat + 3)) ^ 2

private lemma spliceKernelFactor_bounds (d : Dim) (r : ℕ) :
    1 ≤ spliceKernelFactor d r ∧
      (1 + (r : ℝ)) ^ (3 * d.toNat + 3) ≤ spliceKernelFactor d r := by
  let R : ℝ := (1 + (r : ℝ)) ^ (3 * d.toNat + 3)
  let T : ℝ := (2 : ℝ) ^ (3 * d.toNat + 3)
  have hR : 1 ≤ R := by
    apply splice_one_le_pow
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have hT : 1 ≤ T := splice_one_le_pow (by norm_num) _
  have hsq : R ≤ R ^ 2 := by
    nlinarith [sq_nonneg (R - 1)]
  have hprod : R ^ 2 ≤ T * R ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hT (sq_nonneg R)
  have hRT : R ≤ T * R ^ 2 := hsq.trans hprod
  change 1 ≤ T * R ^ 2 ∧ R ≤ T * R ^ 2
  exact ⟨hR.trans hRT, hRT⟩

private lemma splice_inv_pow_comparison {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 1 + u ≤ 2 * (1 + v)) (p : ℕ) :
    ((1 + v) ^ p)⁻¹ ≤ (2 : ℝ) ^ p * ((1 + u) ^ p)⁻¹ := by
  have hu' : 0 < 1 + u := by linarith
  have hv' : 0 < 1 + v := by linarith
  have hp : (1 + u) ^ p ≤ (2 : ℝ) ^ p * (1 + v) ^ p := by
    calc
      (1 + u) ^ p ≤ (2 * (1 + v)) ^ p := by
        gcongr
      _ = (2 : ℝ) ^ p * (1 + v) ^ p := by rw [mul_pow]
  have hdiv : (1 : ℝ) / (1 + v) ^ p ≤ (2 : ℝ) ^ p / (1 + u) ^ p := by
    apply (div_le_div_iff₀ (pow_pos hv' p) (pow_pos hu' p)).2
    simpa only [one_mul] using hp
  simpa only [one_div, div_eq_mul_inv, one_mul] using hdiv

private lemma splice_kernel_three_point {A : Type} {n : ℕ}
    {dist : A → A → ℝ}
    (hnn : ∀ x y, 0 ≤ dist x y)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (x z y : A) :
    kernel n dist x z * kernel n dist z y ≤
      (2 : ℝ) ^ (3 * n + 3) *
        (kernel n dist z y + kernel n dist x z) * kernel n dist x y := by
  let p : ℕ := 3 * n + 3
  have hxz : 0 ≤ kernel n dist x z := (kernel_pos hnn x z).le
  have hzy : 0 ≤ kernel n dist z y := (kernel_pos hnn z y).le
  have hxy : 0 ≤ kernel n dist x y := (kernel_pos hnn x y).le
  rcases le_total (dist x z) (dist z y) with h | h
  · have hc : kernel n dist z y ≤ (2 : ℝ) ^ p * kernel n dist x y := by
      simpa only [kernel, p] using
        splice_inv_pow_comparison (hnn x y) (hnn z y)
          (by linarith [htri x z y]) (3 * n + 3)
    calc
      kernel n dist x z * kernel n dist z y ≤
          kernel n dist x z * ((2 : ℝ) ^ p * kernel n dist x y) :=
        mul_le_mul_of_nonneg_left hc hxz
      _ = (2 : ℝ) ^ p * kernel n dist x z * kernel n dist x y := by ring
      _ ≤ (2 : ℝ) ^ p *
          (kernel n dist z y + kernel n dist x z) * kernel n dist x y := by
        apply mul_le_mul_of_nonneg_right _ hxy
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hzy) (by positivity)
  · have hc : kernel n dist x z ≤ (2 : ℝ) ^ p * kernel n dist x y := by
      simpa only [kernel, p] using
        splice_inv_pow_comparison (hnn x y) (hnn x z)
          (by linarith [htri x z y]) (3 * n + 3)
    calc
      kernel n dist x z * kernel n dist z y ≤
          ((2 : ℝ) ^ p * kernel n dist x y) * kernel n dist z y :=
        mul_le_mul_of_nonneg_right hc hzy
      _ = (2 : ℝ) ^ p * kernel n dist z y * kernel n dist x y := by ring
      _ ≤ (2 : ℝ) ^ p *
          (kernel n dist z y + kernel n dist x z) * kernel n dist x y := by
        apply mul_le_mul_of_nonneg_right _ hxy
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hxz) (by positivity)

private lemma splice_kernel_pair_bound {d : Dim} {L : ℕ} [NeZero L]
    {r : ℕ} {a b z : V d L}
    (ha : distance (d := d) a z ≤ r)
    (hb : distance (d := d) b z ≤ r) (x y : V d L) :
    kernel d.toNat (distance (d := d)) x b *
        kernel d.toNat (distance (d := d)) a y ≤
      spliceKernelFactor d r *
        (kernel d.toNat (distance (d := d)) z y +
          kernel d.toNat (distance (d := d)) x z) *
        kernel d.toNat (distance (d := d)) x y := by
  let R : ℝ := (1 + (r : ℝ)) ^ (3 * d.toNat + 3)
  have hn (u v : V d L) :
      0 ≤ kernel d.toNat (distance (d := d)) u v :=
    (kernel_pos distance_nonneg u v).le
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hxb :
      kernel d.toNat (distance (d := d)) x b ≤
        R * kernel d.toNat (distance (d := d)) x z :=
    (torus_kernel_comparable_right (r := r) hb x).1
  have hay :
      kernel d.toNat (distance (d := d)) a y ≤
        R * kernel d.toNat (distance (d := d)) z y :=
    (torus_kernel_comparable_left (r := r) ha y).1
  have hthree :=
    splice_kernel_three_point (n := d.toNat) (dist := distance (d := d))
      distance_nonneg distance_triangle x z y
  calc
    kernel d.toNat (distance (d := d)) x b *
        kernel d.toNat (distance (d := d)) a y ≤
        (R * kernel d.toNat (distance (d := d)) x z) *
          (R * kernel d.toNat (distance (d := d)) z y) :=
      mul_le_mul hxb hay (hn a y) (mul_nonneg hR (hn x z))
    _ = R ^ 2 *
        (kernel d.toNat (distance (d := d)) x z *
          kernel d.toNat (distance (d := d)) z y) := by ring
    _ ≤ R ^ 2 *
        ((2 : ℝ) ^ (3 * d.toNat + 3) *
          (kernel d.toNat (distance (d := d)) z y +
            kernel d.toNat (distance (d := d)) x z) *
          kernel d.toNat (distance (d := d)) x y) :=
      mul_le_mul_of_nonneg_left hthree (sq_nonneg R)
    _ = spliceKernelFactor d r *
        (kernel d.toNat (distance (d := d)) z y +
          kernel d.toNat (distance (d := d)) x z) *
        kernel d.toNat (distance (d := d)) x y := by
      dsimp only [spliceKernelFactor, R]
      ring

section Algebra

variable {A : Type} [Fintype A] [DecidableEq A]

private lemma splice_hole_mem {X : Config A} {x : A} (hx : x ∈ holes X) :
    (false, x) ∈ X := by
  simpa only [holes, Finset.mem_filter, Finset.mem_univ, true_and] using hx

private lemma splice_hole_ne {X : Config A} {a u : A}
    (ha : (false, a) ∉ X) (hu : u ∈ holes X) : u ≠ a := by
  intro h
  subst u
  exact ha (splice_hole_mem hu)

private lemma splice_complement_eq {X : Config A} {a b x : A}
    (ha : (false, a) ∉ X) (hb : (true, b) ∉ X) (hx : x ∈ holes X) :
    (X ∪ {(false, a), (true, b)}) \ {(false, x), (true, b)} =
      X.image (move (false, x) a) := by
  have hx' := splice_hole_mem hx
  have hxa : x ≠ a := splice_hole_ne ha hx
  have hax : a ≠ x := Ne.symm hxa
  ext v
  rw [mem_image_move]
  rcases v with ⟨c, y⟩
  cases c
  · by_cases hyx : y = x
    · subst y
      simp [move, ha]
    · by_cases hya : y = a
      · subst y
        simp [move, hx', hax]
      · simp [move, Equiv.swap_apply_def,
          hyx, hya]
  · by_cases hyb : y = b
    · subst y
      simp [move, hb]
    · simp [move, hyb]

private lemma splice_singleton_valid (x b : A) :
    Valid ({(false, x), (true, b)} : Config A) {(x, b)} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    simp [doubles, eq_comm]
  · intro y hy
    have hy' : y = x := by simpa using hy
    subst y
    simp [holes]
  · intro p hp q hq _
    have hp' : p = (x, b) := by simpa using hp
    have hq' : q = (x, b) := by simpa using hq
    exact hp'.trans hq'.symm
  · intro p hp q hq _
    have hp' : p = (x, b) := by simpa using hp
    have hq' : q = (x, b) := by simpa using hq
    exact hp'.trans hq'.symm

private lemma splice_weight_eq_move (W : Weights A)
    {X : Config A} {π : Pairs A} (hπ : Valid X π) {a b x : A}
    (ha : (false, a) ∉ X) (hb : (true, b) ∉ X) (hx : x ∈ holes X)
    (t : Bool) :
    weight W (X ∪ {(false, a), (true, b)}) t
        (movePairs (false, a) x (insert (a, b) π)) =
      (W.w x b * (if t then 1 - W.seed.pair x b else 1)) *
        weight W (X.image (move (false, x) a)) t (movePairs (false, x) a π) := by
  have hx' := splice_hole_mem hx
  have hB : ({(false, x), (true, b)} : Config A) ⊆
      X ∪ {(false, a), (true, b)} := by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv | hv
    · subst v
      exact Finset.mem_union.mpr (Or.inl hx')
    · have hv' : v = (true, b) := Finset.mem_singleton.mp hv
      subst v
      simp
  have hrest :
      Valid ((X ∪ {(false, a), (true, b)}) \ {(false, x), (true, b)})
        (movePairs (false, x) a π) := by
    rw [splice_complement_eq ha hb hx]
    exact valid_move_of_valid (false, x) a hπ
  have hpairs :
      movePairs (false, a) x (insert (a, b) π) =
        {(x, b)} ∪ movePairs (false, x) a π := by
    rw [movePairs_swap (false, x) a]
    simp [movePairs_eq_image, movePair, moveSite_eq]
  have hmarks :
      marks ({(false, x), (true, b)} : Config A) {(x, b)} = ∅ := by
    ext y
    simp [marks, holes]
  have hsingle :
      weight W ({(false, x), (true, b)} : Config A) t {(x, b)} =
        W.w x b * (if t then 1 - W.seed.pair x b else 1) := by
    simp [weight, hmarks]
  rw [hpairs, weight_matching_extension W hB (splice_singleton_valid x b) hrest t,
    hsingle, splice_complement_eq ha hb hx]

omit [Fintype A] [DecidableEq A] in
private lemma splice_seed_pair_factor_le_one (W : Weights A)
    (hs : W.seed.bounded) (t : Bool) (x y : A) :
    (if t then 1 - W.seed.pair x y else 1) ≤ 1 := by
  cases t
  · simp
  · simpa using sub_le_self (1 : ℝ) (hs.2 x y).1

private lemma splice_marks_product_le (W : Weights A)
    (hs : W.seed.bounded) {X : Config A} {π : Pairs A} {a x : A}
    (ha : (false, a) ∉ X) (t : Bool) :
    (∏ u ∈ marks X π,
      if t then 1 - W.seed.single (moveSite (false, x) a false u) else 1) ≤
      2 * ∏ u ∈ marks X π, if t then 1 - W.seed.single u else 1 := by
  have hfix (u : A) (hu : u ∈ marks X π) (hux : u ≠ x) :
      moveSite (false, x) a false u = u := by
    have hua : u ≠ a := splice_hole_ne ha (Finset.mem_sdiff.mp hu).1
    simp [moveSite_eq, Equiv.swap_apply_def,
      hux, hua]
  refine prod_le_mul_prod_of_atMostOne (marks X π)
    (fun u => if t then 1 - W.seed.single (moveSite (false, x) a false u) else 1)
    (fun u => if t then 1 - W.seed.single u else 1)
    (by norm_num) ?_ ?_ ?_
  · intro u hu
    exact seed_single_factor_nonneg hs t u
  · intro u hu v hv hune hvne
    have hux : u = x := by
      by_contra hux
      apply hune
      rw [hfix u hu hux]
    have hvx : v = x := by
      by_contra hvx
      apply hvne
      rw [hfix v hv hvx]
    exact hux.trans hvx.symm
  · intro u hu
    exact seed_single_factor_le_two_mul hs t _ _

private lemma splice_penalty_nonneg (W : Weights A)
    (hw : ∀ u v, 0 ≤ W.w u v) (X : Config A) (π : Pairs A) (x z : A) :
    0 ≤ penalty W (false, x) z X π := by
  unfold penalty
  refine add_nonneg ?_ (Finset.sum_nonneg ?_)
  · split_ifs
    · exact hw _ _
    · norm_num
  · intro p hp
    split_ifs
    · exact add_nonneg (hw _ _) (hw _ _)
    · norm_num

private lemma splice_penalty_mark_le (W : Weights A)
    (hw : ∀ u v, 0 ≤ W.w u v)
    {X : Config A} {π : Pairs A} {x z : A}
    (hx : x ∈ marks X π) :
    W.w x z ≤ penalty W (false, x) z X π := by
  unfold penalty
  rw [ite_eq_left (show (false, x).1 = false ∧
      (false, x).2 ∈ marks X π from ⟨rfl, hx⟩)]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact add_nonneg (hw _ _) (hw _ _)
  · exact le_rfl

private lemma splice_penalty_pair_le (W : Weights A)
    (hw : ∀ u v, 0 ≤ W.w u v)
    {X : Config A} {π : Pairs A} {x z : A} {p : A × A}
    (hp : p ∈ π) (hpx : p.1 = x) :
    W.w z p.2 + W.w x z ≤ penalty W (false, x) z X π := by
  have hsum :
      (if (false, x) = (false, p.1) ∨ (false, x) = (true, p.2)
        then W.w z p.2 + W.w p.1 z else 0) ≤
      ∑ q ∈ π,
        if (false, x) = (false, q.1) ∨ (false, x) = (true, q.2)
        then W.w z q.2 + W.w q.1 z else 0 := by
    have hn : ∀ q ∈ π,
        (0 : ℝ) ≤
          (if (false, x) = (false, q.1) ∨ (false, x) = (true, q.2)
            then W.w z q.2 + W.w q.1 z else 0) := by
      intro q hq
      split_ifs
      · exact add_nonneg (hw z q.2) (hw q.1 z)
      · exact le_rfl
    exact Finset.single_le_sum hn hp
  have hcond :
      (false, x) = (false, p.1) ∨ (false, x) = (true, p.2) :=
    Or.inl (Prod.ext rfl hpx.symm)
  rw [ite_eq_left hcond, hpx] at hsum
  unfold penalty
  apply hsum.trans
  apply le_add_of_nonneg_left
  split_ifs
  · exact hw _ _
  · exact le_rfl

private lemma splice_reweighted_pairs_le (W : Weights A)
    (hw : ∀ u v, 0 ≤ W.w u v) (hs : W.seed.bounded)
    {X : Config A} {π : Pairs A} (hπ : Valid X π) {a b x z : A}
    (ha : (false, a) ∉ X) (hx : x ∈ holes X)
    {M : ℝ} (hM : 0 ≤ M)
    (hmark : W.w x b ≤ M * W.w x z)
    (hpair : ∀ y, W.w x b * W.w a y ≤
      M * (W.w z y + W.w x z) * W.w x y) (t : Bool) :
    W.w x b *
        (∏ p ∈ π,
          W.w (moveSite (false, x) a false p.1) (moveSite (false, x) a true p.2) *
            (if t then
              1 - W.seed.pair
                (moveSite (false, x) a false p.1) (moveSite (false, x) a true p.2)
            else 1)) ≤
      (2 * M) * penalty W (false, x) z X π *
        ∏ p ∈ π, W.w p.1 p.2 * (if t then 1 - W.seed.pair p.1 p.2 else 1) := by
  let f : A × A → ℝ := fun p =>
    W.w p.1 p.2 * (if t then 1 - W.seed.pair p.1 p.2 else 1)
  let g : A × A → ℝ := fun p =>
    W.w (moveSite (false, x) a false p.1) (moveSite (false, x) a true p.2) *
      (if t then
        1 - W.seed.pair
          (moveSite (false, x) a false p.1) (moveSite (false, x) a true p.2)
      else 1)
  change W.w x b * (∏ p ∈ π, g p) ≤
    (2 * M) * penalty W (false, x) z X π * ∏ p ∈ π, f p
  have hf (p : A × A) : 0 ≤ f p :=
    mul_nonneg (hw p.1 p.2) (seed_pair_factor_nonneg hs t p.1 p.2)
  have hpen0 : 0 ≤ penalty W (false, x) z X π :=
    splice_penalty_nonneg W hw X π x z
  have hfix (p : A × A) (hp : p ∈ π) (hpx : p.1 ≠ x) :
      g p = f p := by
    have hpa : p.1 ≠ a :=
      splice_hole_ne ha (hπ.2.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    simp [g, f, moveSite_eq, Equiv.swap_apply_def,
      hpx, hpa]
  by_cases hex : ∃ p ∈ π, p.1 = x
  · obtain ⟨p, hp, hpx⟩ := hex
    have hpen :
        W.w z p.2 + W.w x z ≤ penalty W (false, x) z X π :=
      splice_penalty_pair_le W hw hp hpx
    have hgp :
        g p = W.w a p.2 * (if t then 1 - W.seed.pair a p.2 else 1) := by
      simp [g, moveSite_eq, hpx]
    have hseed :
        (if t then 1 - W.seed.pair a p.2 else 1) ≤
          2 * (if t then 1 - W.seed.pair p.1 p.2 else 1) :=
      seed_pair_factor_le_two_mul hs t a p.2 p.1 p.2
    have hbound :
        W.w x b * g p ≤
          (2 * M) * penalty W (false, x) z X π * f p := by
      calc
        W.w x b * g p =
            (W.w x b * W.w a p.2) *
              (if t then 1 - W.seed.pair a p.2 else 1) := by
          rw [hgp]
          ring
        _ ≤ (M * (W.w z p.2 + W.w x z) * W.w x p.2) *
            (2 * (if t then 1 - W.seed.pair p.1 p.2 else 1)) :=
          mul_le_mul (hpair p.2) hseed
            (seed_pair_factor_nonneg hs t a p.2)
            (mul_nonneg
              (mul_nonneg hM (add_nonneg (hw z p.2) (hw x z)))
              (hw x p.2))
        _ = (2 * M) * (W.w z p.2 + W.w x z) * f p := by
          dsimp only [f]
          rw [hpx]
          ring
        _ ≤ (2 * M) * penalty W (false, x) z X π * f p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpen (mul_nonneg (by norm_num) hM))
            (hf p)
    have hrest :
        (∏ q ∈ π.erase p, g q) = ∏ q ∈ π.erase p, f q := by
      apply Finset.prod_congr rfl
      intro q hq
      have hqπ : q ∈ π := (Finset.mem_erase.mp hq).2
      apply hfix q hqπ
      intro hqx
      exact (Finset.mem_erase.mp hq).1
        (hπ.2.2.2 hqπ hp (hqx.trans hpx.symm))
    have hrest0 : 0 ≤ ∏ q ∈ π.erase p, f q :=
      Finset.prod_nonneg (fun q _ => hf q)
    calc
      W.w x b * (∏ q ∈ π, g q) =
          (W.w x b * g p) * ∏ q ∈ π.erase p, f q := by
        rw [← Finset.mul_prod_erase π g hp, hrest]
        ring
      _ ≤ ((2 * M) * penalty W (false, x) z X π * f p) *
          ∏ q ∈ π.erase p, f q :=
        mul_le_mul_of_nonneg_right hbound hrest0
      _ = (2 * M) * penalty W (false, x) z X π *
          ∏ q ∈ π, f q := by
        rw [← Finset.mul_prod_erase π f hp]
        ring
  · have hxm : x ∈ marks X π := by
      refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
      intro hmem
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hmem
      exact hex ⟨p, hp, hpx⟩
    have hpen : W.w x z ≤ penalty W (false, x) z X π :=
      splice_penalty_mark_le W hw hxm
    have hprod : (∏ p ∈ π, g p) = ∏ p ∈ π, f p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact hfix p hp (fun hpx => hex ⟨p, hp, hpx⟩)
    have hcoeff : W.w x b ≤ (2 * M) * penalty W (false, x) z X π := by
      calc
        W.w x b ≤ M * W.w x z := hmark
        _ ≤ M * penalty W (false, x) z X π :=
          mul_le_mul_of_nonneg_left hpen hM
        _ ≤ (2 * M) * penalty W (false, x) z X π :=
          mul_le_mul_of_nonneg_right (by linarith) hpen0
    rw [hprod]
    exact mul_le_mul_of_nonneg_right hcoeff
      (Finset.prod_nonneg (fun p _ => hf p))

private lemma splice_moved_weight_le (W : Weights A)
    (hw : ∀ u v, 0 ≤ W.w u v) (hs : W.seed.bounded)
    {X : Config A} {π : Pairs A} (hπ : Valid X π) {a b x z : A}
    (ha : (false, a) ∉ X) (hx : x ∈ holes X)
    {M : ℝ} (hM : 0 ≤ M)
    (hmark : W.w x b ≤ M * W.w x z)
    (hpair : ∀ y, W.w x b * W.w a y ≤
      M * (W.w z y + W.w x z) * W.w x y) (t : Bool) :
    W.w x b *
        weight W (X.image (move (false, x) a)) t (movePairs (false, x) a π) ≤
      (4 * M) * penalty W (false, x) z X π * weight W X t π := by
  let f : A × A → ℝ := fun p =>
    W.w p.1 p.2 * (if t then 1 - W.seed.pair p.1 p.2 else 1)
  let g : A × A → ℝ := fun p =>
    W.w (moveSite (false, x) a false p.1) (moveSite (false, x) a true p.2) *
      (if t then
        1 - W.seed.pair
          (moveSite (false, x) a false p.1) (moveSite (false, x) a true p.2)
      else 1)
  let q : A → ℝ := fun u => if t then 1 - W.seed.single u else 1
  let q' : A → ℝ := fun u =>
    if t then 1 - W.seed.single (moveSite (false, x) a false u) else 1
  have hp :
      W.w x b * (∏ p ∈ π, g p) ≤
        (2 * M) * penalty W (false, x) z X π * ∏ p ∈ π, f p :=
    splice_reweighted_pairs_le W hw hs hπ ha hx hM hmark hpair t
  have hm :
      (∏ u ∈ marks X π, q' u) ≤ 2 * ∏ u ∈ marks X π, q u :=
    splice_marks_product_le W hs (x := x) ha t
  have hpf : 0 ≤ ∏ p ∈ π, f p := by
    apply Finset.prod_nonneg
    intro p hp
    exact mul_nonneg (hw p.1 p.2) (seed_pair_factor_nonneg hs t p.1 p.2)
  have hq' : 0 ≤ ∏ u ∈ marks X π, q' u := by
    apply Finset.prod_nonneg
    intro u hu
    exact seed_single_factor_nonneg hs t _
  have hcoeff :
      0 ≤ (2 * M) * penalty W (false, x) z X π * ∏ p ∈ π, f p :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hM)
        (splice_penalty_nonneg W hw X π x z)) hpf
  rw [weight_move_eq]
  change
    W.w x b * ((∏ p ∈ π, g p) * ∏ u ∈ marks X π, q' u) ≤
      (4 * M) * penalty W (false, x) z X π *
        ((∏ p ∈ π, f p) * ∏ u ∈ marks X π, q u)
  calc
    W.w x b * ((∏ p ∈ π, g p) * ∏ u ∈ marks X π, q' u) =
        (W.w x b * ∏ p ∈ π, g p) * ∏ u ∈ marks X π, q' u := by ring
    _ ≤ ((2 * M) * penalty W (false, x) z X π * ∏ p ∈ π, f p) *
        ∏ u ∈ marks X π, q' u :=
      mul_le_mul_of_nonneg_right hp hq'
    _ ≤ ((2 * M) * penalty W (false, x) z X π * ∏ p ∈ π, f p) *
        (2 * ∏ u ∈ marks X π, q u) :=
      mul_le_mul_of_nonneg_left hm hcoeff
    _ = (4 * M) * penalty W (false, x) z X π *
        ((∏ p ∈ π, f p) * ∏ u ∈ marks X π, q u) := by ring

end Algebra

/-- Insert a pair and exchange its hole with an old hole. -/
theorem splice_weight (d : Dim) (r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), s.bounded →
    ∀ X : Config (V d L), ∀ a b z : V d L,
    (false,a) ∉ X → (true,b) ∉ X →
    distance (d := d) a z ≤ r → distance (d := d) b z ≤ r →
    ∀ π ∈ matchings X, ∀ x ∈ holes X, ∀ t : Bool,
    let W := law (d := d) s
    weight W (X ∪ {(false,a),(true,b)}) t
        (movePairs (false,a) x (insert (a,b) π)) ≤
      K * penalty W (false,x) z X π * weight W X t π := by
  refine ⟨4 * spliceKernelFactor d r, ?_, ?_⟩
  · nlinarith [(spliceKernelFactor_bounds d r).1]
  · intro L _ s hs X a b z ha hb haz hbz π hπ x hx t
    let W : Weights (V d L) := law (d := d) s
    change
      weight W (X ∪ {(false, a), (true, b)}) t
          (movePairs (false, a) x (insert (a, b) π)) ≤
        (4 * spliceKernelFactor d r) *
          penalty W (false, x) z X π * weight W X t π
    have hv : Valid X π := (Finset.mem_filter.mp hπ).2
    have hw : ∀ u v, 0 ≤ W.w u v := by
      intro u v
      exact (kernel_pos distance_nonneg u v).le
    have hM : 0 ≤ spliceKernelFactor d r :=
      le_trans (by norm_num) (spliceKernelFactor_bounds d r).1
    have hmark :
        W.w x b ≤ spliceKernelFactor d r * W.w x z := by
      change
        kernel d.toNat (distance (d := d)) x b ≤
          spliceKernelFactor d r * kernel d.toNat (distance (d := d)) x z
      exact le_trans (torus_kernel_comparable_right (r := r) hbz x).1
        (mul_le_mul_of_nonneg_right (spliceKernelFactor_bounds d r).2
          (kernel_pos distance_nonneg x z).le)
    have hpair : ∀ y, W.w x b * W.w a y ≤
        spliceKernelFactor d r * (W.w z y + W.w x z) * W.w x y := by
      intro y
      exact splice_kernel_pair_bound haz hbz x y
    have hf :
        W.w x b * (if t then 1 - W.seed.pair x b else 1) ≤ W.w x b := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left
          (splice_seed_pair_factor_le_one W hs t x b) (hw x b)
    calc
      weight W (X ∪ {(false, a), (true, b)}) t
          (movePairs (false, a) x (insert (a, b) π)) =
          (W.w x b * (if t then 1 - W.seed.pair x b else 1)) *
            weight W (X.image (move (false, x) a)) t (movePairs (false, x) a π) :=
        splice_weight_eq_move W hv ha hb hx t
      _ ≤ W.w x b *
          weight W (X.image (move (false, x) a)) t (movePairs (false, x) a π) :=
        mul_le_mul_of_nonneg_right hf
          (weight_nonneg W hw hs
            (X.image (move (false, x) a)) t (movePairs (false, x) a π))
      _ ≤ (4 * spliceKernelFactor d r) *
          penalty W (false, x) z X π * weight W X t π :=
        splice_moved_weight_le W hw hs hv ha hx hM hmark hpair t

end FromZero.Match
