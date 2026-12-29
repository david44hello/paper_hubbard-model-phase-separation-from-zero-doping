-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadAmounts
public import FromZero.SeedMultiplier
public import FromZero.FineCount
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}
variable {t : G.Record} {i : ℕ} {δ a : ℝ}

/-- The leading price splits exactly into a dyadic surface term and
the squared noise times the normalized squared steepness. -/
lemma leadingPart_split (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) :
    leadingPart G U b c A t X i =
      A*c*(1/2:ℝ)^(i+1) *
        (Layout.gap b i * G.scale U i ^ (d.toNat-1) * nonfullCount G U t X i) +
      A / G.scale U 0 ^ 2 * (G.steep U b c i ^ 2 / G.scale U i ^ d.toNat) *
        G.noise U b c i ^ 2 * (charged G U t X i).card := by
  have hℓ := unit_volume_pos G hu i
  have hv := pow_pos hℓ d.toNat
  have hg : 0 < Layout.gap b i := by
    unfold Layout.gap
    positivity
  have he : 2*d.toNat-1 = d.toNat-1+d.toNat := by
    cases d <;> decide
  have hsteep : G.steep U b c i ^ 2 / G.scale U i ^ d.toNat =
      c * (1/2:ℝ)^(i+1) * Layout.gap b i *
        G.scale U i ^ (d.toNat-1) * G.scale U 0 ^ 2 := by
    rw [Layout.steep,Real.sq_sqrt (by positivity),div_eq_iff hv.ne',
      he,pow_add (G.scale U i) (d.toNat-1) d.toNat]
    ring
  have hcoeff : G.steep U b c i ^ 2 / G.scale U i ^ (2*d.toNat) *
      (A / G.scale U 0 ^ 2 * G.scale U i ^ d.toNat) =
      A / G.scale U 0 ^ 2 * (G.steep U b c i ^ 2 / G.scale U i ^ d.toNat) := by
    rw [pow_mul',sq (G.scale U i ^ d.toNat),← div_div,
      mul_left_comm,div_mul_cancel₀ _ hv.ne']
  rw [leadingPart,hcoeff,mul_add]
  congr 1
  · rw [hsteep,mul_left_comm (A / G.scale U 0 ^ 2),
      div_mul_cancel₀ _ (pow_pos (unit_volume_pos G hu 0) 2).ne']
    ring
  · exact (mul_assoc _ _ _).symm

/-- The integer multiplier of every level is at least one. -/
lemma base_scale_le_level (G : Layout d L) (hu : 0 < U) (i : ℕ) :
    G.scale U 0 ≤ G.scale U i := by
  have hm : 1 ≤ G.mult i := G.positive i
  unfold Layout.scale Layout.sideAt
  rw [G.base]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_right G.q hm))
    (HubbardSurface.polaronR_pos d hu).le

/-- Nonnegativity of the layout loss holds for arbitrary angle
parameters since both steepness and noise enter through squares. -/
lemma levelLoss_nonnegative (G : Layout d L) (hu : 0 < U)
    (hK : 0 ≤ K) (b c : ℝ) (i : ℕ) :
    0 ≤ ChainRate.levelLoss K G U b c i := by
  have hℓ := unit_volume_pos G hu i
  unfold ChainRate.levelLoss
  positivity

/-- The noise coefficient of a charged block is bounded by the
level loss once its constant dominates the leading multiplier. -/
lemma leading_noise_le (hu : 0 < U) (hA : 0 ≤ A)
    (hs : 1 ≤ G.scale U 0) (hrate : 0 ≤ K) (hdom : A ≤ K) :
    A / G.scale U 0 ^ 2 * (G.steep U b c i ^ 2 / G.scale U i ^ d.toNat) *
      G.noise U b c i ^ 2 ≤ ChainRate.levelLoss K G U b c i := by
  have hp : A / G.scale U 0 ^ 2 ≤ K * Real.exp (K * Real.sqrt (G.scale U 0)) := by
    refine (div_le_self hA (one_le_pow₀ hs)).trans (hdom.trans ?_)
    exact le_mul_of_one_le_right hrate
      (Real.one_le_exp (mul_nonneg hrate (Real.sqrt_nonneg _)))
  have hq : 0 ≤ G.steep U b c i ^ 2 / G.scale U i ^ d.toNat :=
    div_nonneg (sq_nonneg _) (pow_nonneg (unit_volume_pos G hu i).le _)
  unfold ChainRate.levelLoss
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp hq) (sq_nonneg _)

/-- Proposition 5.3. At each level the nonfull charge is paid by
the surface bound and the remaining noise by the level loss times
the charged volume. -/
theorem leading_level (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (hA : 0 ≤ A)
    (hs : 1 ≤ G.scale U 0)
    {k : ℝ} (hk : 0 < k) (hsurf : surfaceControl G U b k t X)
    (hrate : 0 ≤ K) (hdom : A ≤ K) (hi : i ≤ G.k) :
    leadingPart G U b c A t X i ≤
      (A*c/k)*(1/2:ℝ)^(i+1) * surfaceCost G U t X +
      ChainRate.levelLoss K G U b c i * G.scale U i ^ d.toNat *
        (charged G U t X i).card := by
  rw [leadingPart_split hu hb hc]
  apply add_le_add
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hk]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsurf.1 i hi)
      (by positivity : 0 ≤ A*c*(1/2:ℝ)^(i+1)))
    exact le_of_eq (by ring)
  · have hv : 1 ≤ G.scale U i ^ d.toNat :=
      one_le_pow₀ (hs.trans (base_scale_le_level G hu i))
    have hl := levelLoss_nonnegative G hu hrate b c i
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (leading_noise_le hu hA hs hrate hdom).trans
      (le_mul_of_one_le_right hl hv)

/-- Proposition 5.3. Below the terminal level the charged volume
is controlled by the next scale. Its decay estimate leaves a
summable dyadic multiple of the surface cost. -/
theorem noise_lower_level (hu : 0 < U) (hs : 1 ≤ G.scale U 0) {k : ℝ}
    (hsurf : surfaceControl G U b k t X) (hi : i < G.k) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hdec : ChainRate.levelLoss K G U b c i * G.scale U (i+1) ^ d.toNat ≤
      δ*(1/2:ℝ)^(i+1)) :
    ChainRate.levelLoss K G U b c i * G.scale U i ^ d.toNat *
      (charged G U t X i).card ≤
      δ*3^d.toNat * (1/2:ℝ)^(i+1) * surfaceCost G U t X := by
  have hp : 0 ≤ Labels.P G U t X := pay_nonnegative G hu t X _
  have hP : Labels.P G U t X ≤ surfaceCost G U t X := by
    unfold surfaceCost
    exact le_mul_of_one_le_left hp (one_le_pow₀ hs)
  have hl := levelLoss_nonnegative G hu hK b c i
  calc
    _ = ChainRate.levelLoss K G U b c i *
        ((charged G U t X i).card * G.scale U i ^ d.toNat) := by ring
    _ ≤ ChainRate.levelLoss K G U b c i *
        (3^d.toNat * G.scale U (i+1) ^ d.toNat * Labels.P G U t X) :=
      mul_le_mul_of_nonneg_left (hsurf.2 i hi) hl
    _ = (ChainRate.levelLoss K G U b c i * G.scale U (i+1) ^ d.toNat) *
        (3^d.toNat * Labels.P G U t X) := by ring
    _ ≤ δ*(1/2:ℝ)^(i+1) * (3^d.toNat * surfaceCost G U t X) :=
      mul_le_mul hdec (mul_le_mul_of_nonneg_left hP (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

end FromZero.Record
