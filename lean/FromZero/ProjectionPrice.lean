-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LayerAllowance
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf
variable {G : Layout d L} {t : G.Record} {D₀ : Setup} {b c δ S η m : ℝ} {M h : ℕ}
    {I : SetOfSites d L} {u : Draw d G.q} {n : ℕ} {P₀ : Recorded d L n}

lemma pay_scalar {a p j l v s t B T R U δ : ℝ}
    (hp : 0 ≤ p) (hj : 0 ≤ j) (hl : 0 ≤ l) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hR : 1 ≤ R) (hv : 1 ≤ v) (ha : s ≤ B*p + 4*l + t*j)
    (hB : T / v * B ≤ δ) (h₄ : T*4 ≤ δ*U) (ht : T*t ≤ δ*U)
    (hpa : p ≤ a) :
    T/v * s ≤ δ*a + δ*(R*U*l + R*U*j) := by
  have hv' := zero_lt_one.trans_le hv
  have h₁ := mul_le_mul_of_nonneg_right hB hp
  have h₂ : T/v * 4 ≤ δ*(R*U) := by
    have h₀ : 0 ≤ δ*U := (mul_nonneg hT (by norm_num : (0:ℝ) ≤ 4)).trans h₄
    rw [div_mul_eq_mul_div]
    exact (div_le_self (by positivity) hv).trans (h₄.trans (by
      linarith only [le_mul_of_one_le_left h₀ hR]))
  have h₃ : T/v * t ≤ δ*(R*U) := by
    have h₀ : 0 ≤ δ*U := (mul_nonneg hT (by norm_num : (0:ℝ) ≤ 4)).trans h₄
    rw [div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right ht hv'.le).trans ((div_le_self h₀ hv).trans ?_)
    linarith only [le_mul_of_one_le_left h₀ hR]
  exact (mul_le_mul_of_nonneg_left ha (div_nonneg hT hv'.le)).trans (by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hl,mul_le_mul_of_nonneg_right h₃ hj,
      mul_le_mul_of_nonneg_left hpa hδ])

lemma base_le_area (hu : 0 < U) (hg : standard G U) (t : G.Record) (ψ : Vec d L) :
    avg (d := d) ψ (P G U t) ≤ area G U t ψ :=
  le_mul_of_one_le_left (avg_nonnegative ψ (f := P G U t)
    (fun _ => pay_nonnegative G hu t _ _)) (one_le_pow₀ hg.2.2.2.1)

lemma pay_touch (hu : 0 < U) (hr : 1 ≤ polaronR d U) (hg : standard G U)
    (hδ : 0 < δ) (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hs : Supported G U b c t ψ)
    (hq : affordable G D₀ U δ) (A : SetOfSites d L) :
    localRate d D₀.C₀ / polaronR d U^d.toNat *
      (∑ x ∈ collar G t, count (filled A (pureState (d := d) ψ hn)) x) ≤
    δ * area G U t ψ + δ * (pairs G U t ψ + path G U b c t ψ) := by
  obtain ⟨_,_,hB,_,h₄,hj⟩ := hq
  have hd := Finset.sum_le_sum (s := collar G t) fun x _ =>
    filled_count A (pureState (d := d) ψ hn) x
  rw [count_sum (pureState (d := d) ψ hn),pure_avg] at hd
  have hp := avg_nonnegative ψ (f := P G U t) (fun _ => pay_nonnegative G hu t _ _)
  have hl := avg_nonnegative ψ (selected_nn (collar G t))
  have hJ := avg_nonnegative ψ (J_nonnegative G hu b c t)
  exact pay_scalar hp hJ hl hδ.le (rate_nn d D₀) (one_le_pow₀ hr) (one_le_pow₀ hr)
    (hd.trans (collar_defect_avg hu hg hb ht hh hψ hs)) hB h₄ hj (base_le_area hu hg t ψ)

lemma pay_double (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (hq : affordable G D₀ U δ) (A : SetOfSites d L) :
    272 * (d.toNat:ℝ) * polaronR d U^2 *
      (filled A (pureState (d := d) ψ hn)).avg (localDoublons (collar G t)) ≤
    δ * pairs G U t ψ := by
  have hd := filled_doubles A (collar G t) (pureState (d := d) ψ hn)
  rw [pure_avg] at hd
  have hp := avg_nonnegative ψ (selected_nn (collar G t))
  have hc := mul_le_mul_of_nonneg_right hq.2.2.2.1 (mul_nonneg (sq_nonneg (polaronR d U)) hp)
  refine (mul_le_mul_of_nonneg_left (hd.trans (double_avg hh hψ _)) (by positivity :
    0 ≤ 272 * (d.toNat:ℝ) * polaronR d U^2)).trans ?_
  unfold pairs
  linarith only [hc]

end FromZero.Patch
