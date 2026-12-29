-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HighRealization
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

open Coherent Restore FixedU.Marginal
variable {D₀ : Setup} {m p b η δ ξ H : ℝ} {n : ℕ}
    {P₀ : Recorded d L n} {g₀ : TJConf (V d L) → ℝ}
open GluePrice
variable {σ M : ℝ}

structure HighData (D₀ : Setup) (Z : Potential d L) (U b m σ δ M ξ : ℝ) where
  p : ℝ
  approx : |p - Leaf.pressure d U b m| ≤ ξ
  trial : TrialData D₀ Z U m p
  large : 300000 ≤ U
  nonneg : 0 ≤ adjusted d D₀ U m
  slope : |adjusted d D₀ U m - kappaConst d| ≤ σ
  sea : seaBulkDefect d L (polaronR d U) (adjusted d D₀ U m) + 2 * (D₀.C/U) + p ≤ M
  witness : HighWitness D₀ Z U b m p ξ δ

theorem high_states (d : Dim) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hσ : 0 < σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hM : 0 < M) :
    ∀ᶠ U : ℝ in atTop, 0 < U ∧ ∀ m, supportAt d U b m →
      ∀ x : ℝ, 0 < x → ∃ ξ ∈ Set.Ioc (0:ℝ) x, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      ∀ Z : Potential d L, Applies (setupFor d) U Z →
        Nonempty (HighData (setupFor d) Z U b m σ δ M ξ) := by
  obtain ⟨R₀,a,_,ha,hsea⟩ := seaBulkDefect_eventually_le d (by positivity : 0 < M/4)
  have hk := Sec1.kappaConst_pos d
  have hρ := Sec1.rhoStarConst_pos d
  have hb' := hb.1
  let t := min (min (min σ a) (kappaConst d)) (min (δ/4) (M/8))
  have ht : 0 < t :=
    lt_min (lt_min (lt_min hσ ha) hk) (lt_min (by positivity) (by positivity))
  obtain ⟨⟨⟨htσ,hta⟩,htk⟩,htδ,htM⟩ :=
    (show ((t ≤ σ ∧ t ≤ a) ∧ t ≤ kappaConst d) ∧ t ≤ δ/4 ∧ t ≤ M/8 by
      simpa only [le_min_iff] using (show t ≤ min (min (min σ a) (kappaConst d))
        (min (δ/4) (M/8)) from le_rfl))
  filter_upwards [reference_scales d (setupFor d) hb ht,trial_data d hb,
    (radius_tends d).eventually_ge_atTop R₀,eventually_gt_atTop (0:ℝ)]
    with U hsc htrial hR hu
  refine ⟨hu,?_⟩
  intro m hm x hx
  let ξ := min x (min t (b*rhoStarConst d))
  have hξ : 0 < ξ := lt_min hx (lt_min ht (by positivity))
  have ht' : ξ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hbξ : ξ ≤ b*rhoStarConst d := (min_le_right _ _).trans (min_le_right _ _)
  have hs := hsc m hm
  obtain ⟨N,_,hN⟩ := hsea _ _ hR (hs.adjusted_near.trans hta)
  refine ⟨ξ,⟨hξ,min_le_left _ _⟩,?_⟩
  filter_upwards [dense_reference (D₀ := setupFor d) hu hm (half_pos hξ),
    htrial m hm _ (half_pos hξ),eventually_ge_atTop N] with L hchoice hlow hl
  intro inst Z hz
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos _) hz.2.1,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hz.2.1)⟩
  obtain ⟨j,hj,ψ,hψ,hn,hd,_,hf⟩ := hchoice Z hz
  let f := pureState (d := d) ψ hn
  let p := Leaf.pressure d U b m + ξ/2
  have hp : 0 ≤ p := add_nonneg hs.price.1 (half_pos hξ).le
  have hmc : |f.avg (chargeOp Finset.univ) / volume d U L - upper d b| ≤ ξ := by
    unfold f
    rw [ground_charge hj hψ]
    exact hd.trans (by linarith only [hξ])
  have he : box Z U m f Finset.univ ≤ (-p+ξ)*volume d U L := by
    unfold f p
    linarith only [hf]
  obtain ⟨W⟩ := high_realization hs (hlow Z hz) hev hbξ hδ₁
    (by linarith only [ht',htδ,hδ]) hp hmc he
  refine ⟨⟨p,?_,hlow Z hz,hs.large,?_,hs.adjusted_near.trans htσ,?_,W⟩⟩
  · unfold p
    rw [abs_le]; constructor <;> linarith only [hξ]
  · linarith only [htk,(abs_le.mp hs.adjusted_near).1]
  unfold p
  linarith only [hN L hl,hs.tail,hs.price.2,ht',htM,hM]

end FromZero.Patch
