-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafTarget
public import FromZero.FlatProfile
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

lemma relative_seed (G : Layout d L) (hu : 0 < U) (b c : ℝ) (t : G.Record)
    (x y : V d L) (w : ℝ)
    (h : ∀ B : SetOfSites d L, ∀ p ≤ 2*d.toNat+2, decay G B p y ≤ w * decay G B p x) :
    seed G U b c t y ≤ w * seed G U b c t x := by
  have hq := unit_volume_pos G hu 0
  rw [seed_eq_sum]
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  rw [mul_add w,mul_left_comm w,mul_left_comm w (Real.sqrt U)⁻¹]
  refine add_le_add (mul_le_mul_of_nonneg_left (h _ _ (by omega)) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm w]
  exact mul_le_mul_of_nonneg_left (h _ _ le_rfl)
    (ite_nonneg le_rfl (seedNodeWeight_nonnegative G hu b c i (t i a)))

theorem singles_regular (G : Layout d L) (hu : 0 < U) (b c : ℝ) (t : G.Record)
    (r : ℕ) {C : ℝ} (hC : 1 ≤ C) (hr : (2:ℝ)^(2*d.toNat+2) * (r:ℝ) ≤ C)
    (hq : C ≤ (G.q:ℝ))
    (hs : ∀ x, seed G U b c t x ≤ 1/2) :
    (singles (seed G U b c t)).good d.toNat r (distance (d := d)) C (C/G.q) := by
  have hq₀ := zero_lt_one.trans_le (hC.trans hq)
  have hr' : (r:ℝ) ≤ G.q :=
    (le_mul_of_one_le_left (Nat.cast_nonneg r)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (hr.trans hq)
  refine singles_good_of_ratio (fun x => ⟨seed_nonnegative G hu b c t x,hs x⟩)
    ⟨div_nonneg (zero_le_one.trans hC) hq₀.le,(div_le_one hq₀).mpr hq⟩
    (distance_comm (d := d)) ?_ ?_
  · intro x y hxy
    refine relative_seed G hu b c t x y _ fun B p hp => ?_
    refine (decay_near G B p r hr' hxy).trans ?_
    have h₁ := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp) (Nat.cast_nonneg r)).trans hr
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_right h₁ hq₀.le)) (decay_nonnegative G B p x)
  intro x y
  refine relative_seed G hu b c t x y _ fun B p hp => ?_
  have hxy := distance_nonneg (d := d) x y
  exact (decay_long_range G B hp x y).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) hC) (decay_nonnegative G B p x))

end FromZero.Leaf
