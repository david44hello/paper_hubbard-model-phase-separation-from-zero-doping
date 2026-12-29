-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Collar
public import FromZero.JointCleaning
public import FromZero.UniformFloor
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

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

def area (G : Layout d L) (U : ℝ) (t : G.Record) (ψ : Vec d L) :=
  G.scale U 0 ^ (d.toNat-1) * avg (d := d) ψ (P G U t)

def path (G : Layout d L) (U b c : ℝ) (t : G.Record) (ψ : Vec d L) :=
  polaronR d U ^ 2 * U * avg (d := d) ψ (Jcost G U b c t)

def pairs (G : Layout d L) (U : ℝ) (t : G.Record) (ψ : Vec d L) :=
  polaronR d U ^ 2 * U * avg (d := d) ψ (selected (collar G t))

def joint (G : Layout d L) (U b c : ℝ) (t : G.Record) :=
  surfaceSeeds (collar G t) (seed G U b c t)

lemma costs_nonneg (G : Layout d L) (hu : 0 < U) (b c : ℝ) (t : G.Record) (ψ : Vec d L) :
    0 ≤ area G U t ψ ∧ 0 ≤ path G U b c t ψ ∧ 0 ≤ pairs G U t ψ := by
  have hs := unit_volume_pos G hu 0
  exact ⟨mul_nonneg (by positivity) (avg_nonnegative ψ fun _ => pay_nonnegative G hu t _ _),
    mul_nonneg (by positivity) (avg_nonnegative ψ (J_nonnegative G hu b c t)),
    mul_nonneg (by positivity) (avg_nonnegative ψ (selected_nn _))⟩

lemma exchange_scale (d : Dim) (hu : 0 < U) :
    polaronR d U ^ 2 * exchangeJ U = polaronR d U ^ (-d.toReal) := by
  have hr := HubbardSurface.polaronR_pos d hu
  rw [Real.rpow_neg hr.le,rpow_dim,exchangeJ,← mul_div_assoc,div_eq_iff hu.ne']
  conv_rhs =>
    arg 2
    rw [energy_scale_eq d hu]
  rw [pow_add]
  field_simp

lemma ratio_scaled (G : Layout d L) (hu : 0 < U) (he : 0 ≤ ε) (hC : 1 ≤ C) :
    polaronR d U ^ 2 * ((C/G.q)^2 + ε * exchangeJ U) ≤
      C^2 * ((G.scale U 0 ^ 2)⁻¹ + ε * polaronR d U ^ (-d.toReal)) := by
  have hr := HubbardSurface.polaronR_pos d hu
  have hq := unit_volume_pos G hu 0
  rw [mul_add,mul_add,mul_left_comm _ ε,exchange_scale d hu,q_scale G hu]
  refine add_le_add (le_of_eq ?_) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC))
  field_simp

theorem scaled_single {δ a : ℝ} (hu : 0 < U) (he : 0 ≤ ε) (hC : 1 ≤ C)
    (hc : Record.seedPrice G U b c ε δ a) (ht : t ∈ leaves G)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1)
    (hs : Supported G U b c t ψ) :
    polaronR d U ^ 2 * ((C/G.q)^2 + ε*exchangeJ U) *
      Clean.countMean (d := d) (joint G U b c t) ψ (seed G U b c t) ≤
      C^2 * (δ * (area G U t ψ + path G U b c t ψ) + a*h) := by
  rw [joint,avg_seed]
  have h₁ := avg_seed_price hc ht hh hψ hn hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
  rw [← mul_assoc (C^2)]
  exact mul_le_mul_of_nonneg_right (ratio_scaled G hu he hC)
    (avg_nonnegative ψ (Record.seed_amount_nn hu G b c t))

end FromZero.Leaf
