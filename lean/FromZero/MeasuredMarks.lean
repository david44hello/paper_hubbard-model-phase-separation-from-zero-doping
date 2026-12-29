-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.JointSample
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

open Labels Leaf ExactHubbard.Coherent WeakExchange.Flex WeakExchange.Absorb
variable {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c : ℝ}

variable {S : SpinTable d L}
    {hn : ‖ψ‖ = 1} {a : V d L}

def inReach (G : Layout d L) (t : G.Record) (a : V d L) :=
  a ∈ G.centers 0 ∧ ∃ y ∈ G.centers 0, y ∉ voids G t ∧ torusMaxDist a y ≤ 6 * G.q

lemma intact (ha : inReach G t a) (hx : G.grid.χ a x ≠ 0) (u : Draw d G.q) :
    x ∉ voidSide G t u := by
  intro h
  obtain ⟨hc,y,hy,hn,hdy⟩ := ha
  rw [base_corners] at hc
  obtain ⟨z,hz,hxz⟩ := G.grid.support a hc x hx
  have hd : torusMaxDist (foot G x) a ≤ 1*G.q :=
    torusMaxDist_corners_le_of_mem_cube G.grid.positive G.grid.divides
      (Whitney.cornerOf_mem_corners _) hc (foot_mem G x) hz (by omega)
  exact hn (void_side_near h hy ((Whitney.torusMaxDist_triangle _ a _).trans (by omega)))

lemma intact_count (ha : inReach G t a) (u : Draw d G.q) (X : Occupation d L) :
    blockCount (G.grid.χ a) (vacanciesAfter (voidSide G t u) X) =
      Labels.n G X 0 a + partners G X a := by
  rw [← vacancy_split]
  refine Finset.sum_subset Finset.sdiff_subset fun x hx h => ?_
  have hz : G.grid.χ a x = 0 := by_contra fun hh =>
    h (Finset.mem_sdiff.mpr ⟨hx,intact ha hh u⟩)
  rw [hz,zero_pow two_ne_zero]

def markMean (G : Layout d L) (U : ℝ) (a : V d L) (π : Law (Occupation d L)) :=
  π.mean (fun X => Labels.u G U X 0 a)

def extraMean (G : Layout d L) (U : ℝ) (a : V d L) (π : Law (Occupation d L)) :=
  π.mean (fun X => partners G X a / (rhoStarConst d * G.scale U 0 ^ d.toNat))

theorem conditional_split (h : Condition.Matches (original (d := d) ψ hn)
    (vacanciesAfter (voidSide G t u)) S.ν (spinPost S))
    (ha : inReach G t a) (U : ℝ) (i : Fin S.n) (hi : 0 < S.ν.weight i) :
    cubeOcc (S.row i).raw G.grid (polaronR d U) a =
      markMean G U a (Condition.liftLaw h i) + extraMean G U a (Condition.liftLaw h i) := by
  rw [measured_cube h G U a i hi,markMean,extraMean,← Law.mean_add]
  exact congrArg (Condition.liftLaw h i).mean (funext fun X => by rw [intact_count ha,add_div,Labels.u])

lemma extra_nn (hu : 0 < U) (h : Condition.Matches (original (d := d) ψ hn)
    (vacanciesAfter A) S.ν (spinPost S)) {k : ℕ} (hk : k ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L k) (a : V d L) (i : Fin S.n) :
    0 ≤ extraMean G U a (Condition.liftLaw h i) := by
  have hp := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) d.toNat)
  refine (Law.mean_const (Condition.liftLaw h i) 0).symm.le.trans
    (Law.mean_le _ fun X hx => div_nonneg (partners_nonneg G ?_ a) hp.le)
  exact (charge_allowed hk (by_contra fun he => original_support h i hx (hψ X he))).1

theorem extra_average (hu : 0 < U) (h : Condition.Matches (original (d := d) ψ hn)
    (vacanciesAfter A) S.ν (spinPost S)) {k : ℕ} (hk : k ≤ torusSites d L)
    (hψ : ψ ∈ sectorH d L k) {T : SetOfSites d L} (ht : T ⊆ nearCubes G t) :
    S.ν.mean (fun i => ∑ a ∈ T, extraMean G U a (Condition.liftLaw h i)) ≤
      4 * avg (d := d) ψ (selected (collar G t)) /
        (rhoStarConst d * G.scale U 0 ^ d.toNat) := by
  have hp := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu 0) d.toNat)
  have he (i) : ∑ a ∈ T, extraMean G U a (Condition.liftLaw h i) =
      (Condition.liftLaw h i).mean (fun X => (∑ a ∈ T, partners G X a) /
        (rhoStarConst d * G.scale U 0 ^ d.toNat)) := by
    simp_rw [Finset.sum_div,Law.mean_sum]
    rfl
  simp_rw [he,measured_mean]
  rw [show ∀ w : Occupation d L → ℝ, ∀ z : ℝ,
    avg (d := d) ψ (fun X => w X / z) = avg (d := d) ψ w / z by
      intro w z; simp only [FromZero.avg,mul_div_assoc,Finset.sum_div]]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [← Clean.avg_times]
  exact Clean.avg_mono_on fun X hx =>
    partners_total (charge_allowed hk (by_contra fun he => hx (hψ X he))).1 ht

end FromZero.Patch
