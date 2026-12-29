-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalMove
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type}
def growthWeight (dist : A → A → ℝ) (n : ℕ) (x z : A) := (1 + dist x z)^(2*n+2)

/-- Moving the second endpoint within radius `r` costs at most
the growth factor at that radius. -/
private lemma growthWeight_near {d : Dim} {L : ℕ} [NeZero L] {r : ℕ}
    {u z : V d L} (hu : distance (d := d) u z ≤ r) (x : V d L) :
    growthWeight (distance (d := d)) d.toNat x u ≤
      growthWeight (distance (d := d)) d.toNat x z *
        (1 + (r : ℝ))^(2*d.toNat+2) := by
  rw [distance_comm (d := d) u z] at hu
  have h : 1 + distance (d := d) x u ≤
      (1 + distance (d := d) x z) * (1 + (r : ℝ)) := by
    rw [add_mul,one_mul,mul_add,mul_one]
    linarith only [distance_triangle (d := d) x z u, hu,
      mul_nonneg (distance_nonneg (d := d) x z) (Nat.cast_nonneg r)]
  unfold growthWeight
  rw [← mul_pow]
  exact pow_le_pow_left₀
    (add_nonneg zero_le_one (distance_nonneg (d := d) x u)) h _

/-- Lemma 3.4, initial insertion. The uniform constant is
`C * R * max R C`, where `R = (1+r)^(2*d.toNat+2)`. -/
theorem seed_comparison (d : Dim) (r : ℕ) {C : ℝ} (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
    s.good d.toNat r (distance (d := d)) C κ →
    ∀ a b z : V d L, distance (d := d) a z ≤ r → distance (d := d) b z ≤ r →
    let G := growthWeight (distance (d := d)) d.toNat
    s.pair a b ≤ K*s.base z ∧
    (∀ x, s.single a ≤ K*(G x z * (s.single x + s.base x)) ∧
      s.pair x b ≤ K*(G x z * (s.single x + s.base x))) ∧
    ∀ x y, s.pair a y ≤ K*(min (G x z) (G y z) * s.pair x y) ∧
      s.pair x b ≤ K*(min (G x z) (G y z) * s.pair x y) := by
  let R : ℝ := (1 + (r : ℝ))^(2*d.toNat+2)
  let B : ℝ := max R C
  let K : ℝ := C * R * B
  have hR : 1 ≤ R :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg r))
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRB : R ≤ B := le_max_left _ _
  have hCB : C ≤ B := le_max_right _ _
  have hB : 1 ≤ B := hR.trans hRB
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨K,mul_pos (mul_pos hc hRpos) hBpos,?_⟩
  intro L _ s κ hs a b z ha hb G
  obtain ⟨hbounded,_,_,hsingle,hpair,hsum,_⟩ := hs
  have hs₀ (x : V d L) : 0 ≤ s.single x := (hbounded.1 x).1
  have hp₀ (x y : V d L) : 0 ≤ s.pair x y := (hbounded.2 x y).1
  have hb₀ (x : V d L) : 0 ≤ s.base x := hp₀ x x
  have hG (x y : V d L) : 0 ≤ G x y :=
    pow_nonneg (add_nonneg zero_le_one (distance_nonneg (d := d) x y)) _
  have hself (x : V d L) : G x x = 1 := by
    unfold G growthWeight
    rw [distance_self (d := d) x,add_zero,one_pow]
  have hmove (x u : V d L) (hu : distance (d := d) u z ≤ r) :
      G x u ≤ G x z * R :=
    growthWeight_near (d := d) (r := r) hu x
  have hnear (u : V d L) (hu : distance (d := d) u z ≤ r) :
      G z u ≤ R := by
    have h := hmove z u hu
    rwa [hself z,one_mul] at h
  change ∀ x y : V d L, s.single y ≤ C * G x y * s.single x at hsingle
  change ∀ x y u v : V d L,
    s.pair u v ≤ C * G x u * G y v * s.pair x y at hpair
  -- The two one-endpoint specializations of (S2).
  have hleft (x y : V d L) :
      s.pair a y ≤ C * G x a * s.pair x y := by
    have h := hpair x y a y
    rwa [hself y,mul_one] at h
  have hright (x y : V d L) :
      s.pair x b ≤ C * G y b * s.pair x y := by
    have h := hpair x y x b
    rwa [hself x,mul_one] at h
  -- Absorb the displacement and the comparison of the original seed
  -- into the same uniform constant.
  have hscale (x u : V d L) (hu : distance (d := d) u z ≤ r)
      {p q t : ℝ} (hp : p ≤ C * G x u * q) (hq : 0 ≤ q)
      (ht : q ≤ B * t) :
      p ≤ K * (G x z * t) := by
    calc
      p ≤ C * (G x z * R) * (B * t) :=
        hp.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hmove x u hu) hc.le) ht hq
          (mul_nonneg hc.le (mul_nonneg (hG x z) hRpos.le)))
      _ = K * (G x z * t) := by
        unfold K
        ring
  have henlarge {t : ℝ} (ht : 0 ≤ t) : t ≤ B * t :=
    le_mul_of_one_le_left ht hB
  refine ⟨?_,?_,?_⟩
  · -- Both endpoints are near the insertion site.
    have hz : C * G z a * G z b ≤ K :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hnear a ha) hc.le)
        ((hnear b hb).trans hRB) (hG z b) (mul_nonneg hc.le hRpos.le)
    exact (hpair z z a b).trans
      (mul_le_mul_of_nonneg_right hz (hb₀ z))
  · -- An original mark pays for a single seed or a diagonal pair.
    intro x
    have h := henlarge (add_nonneg (hs₀ x) (hb₀ x))
    constructor
    · exact hscale x a ha (hsingle x a) (hs₀ x)
        ((le_add_of_nonneg_right (hb₀ x)).trans h)
    · exact hscale x b hb (hright x x) (hb₀ x)
        ((le_add_of_nonneg_left (hs₀ x)).trans h)
  -- By (S3), either diagonal seed is controlled by the original pair.
  intro x y
  have hp : s.pair x y ≤ B * s.pair x y := henlarge (hp₀ x y)
  have hxy : s.base x + s.base y ≤ B * s.pair x y :=
    (hsum x y).trans (mul_le_mul_of_nonneg_right hCB (hp₀ x y))
  have hx : s.base x ≤ B * s.pair x y :=
    (le_add_of_nonneg_right (hb₀ y)).trans hxy
  have hy : s.base y ≤ B * s.pair x y :=
    (le_add_of_nonneg_left (hb₀ x)).trans hxy
  -- Use the endpoint with the smaller growth weight.
  rcases le_total (G x z) (G y z) with h|h
  · rw [min_eq_left h]
    exact ⟨hscale x a ha (hleft x y) (hp₀ x y) hp,
      hscale x b hb (hright x x) (hb₀ x) hx⟩
  · rw [min_eq_right h]
    exact ⟨hscale y a ha (hleft y y) (hb₀ y) hy,
      hscale y b hb (hright x y) (hp₀ x y) hp⟩

end FromZero.Match
