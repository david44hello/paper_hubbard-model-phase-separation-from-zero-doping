-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.NearMass
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Contours
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

def sparseMass (t : G.Record) (X : Occupation d L) := ∑ z ∈ N G t, n G X 0 z

lemma sparseMass_nn (t : G.Record) (X : Occupation d L) : 0 ≤ sparseMass G t X :=
  Finset.sum_nonneg fun _ _ => n_nonnegative G X _ _

def densityCap (U : ℝ) := 3*(rhoStarConst d * G.scale U 0 ^ d.toNat)

lemma densityCap_pos (hu : 0 < U) : 0 < densityCap G U := by
  have h₁ := Sec1.rhoStarConst_pos d
  have h₂ := unit_volume_pos G hu 0
  unfold densityCap
  positivity

lemma zone_mono {A B : SetOfSites d L} {R D E : ℕ} (h : A ⊆ zone B E) (hr : D+E ≤ R) :
    zone A D ⊆ zone B R := by
  intro z hz
  obtain ⟨a,ha,hza⟩ := in_zone.mp hz
  obtain ⟨y,hy,hay⟩ := in_zone.mp (h ha)
  exact in_zone.mpr ⟨y,hy,(Whitney.torusMaxDist_triangle z a y).trans
    ((Nat.add_le_add hza hay).trans hr)⟩

lemma zone_bound (hu : 0 < U) (t : G.Record) (X : Occupation d L)
    {B : SetOfSites d L} {w r : ℕ}
    (hB : B ⊆ zone (N G t) (w*r*G.q)) (hr : 1 ≤ r) :
    fullCells G t B ≤ ((2*(w:ℝ)+1)^d.toNat * P G U t X) * (r:ℝ)^d.toNat := by
  have hsub : B ∩ F G t ⊆ F G t ∩ thick G (N G t) (w*r) := by
    intro z hz
    obtain ⟨hb,hf⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨hf,Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hf).1,in_zone.mp (hB hb)⟩⟩
  have hP : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    ((boundary_volume G hu t X (w*r)).trans ?_)
  rw [mul_right_comm _ (P G U t X),← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hP
  push_cast
  linarith only [show (1:ℝ) ≤ r by exact_mod_cast hr]

lemma growing_mass (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    {A I : SetOfSites d L} {D E R r : ℕ} (hr : 1 ≤ r)
    (hA : A ⊆ zone I D) (hI : I ⊆ zone (N G t) E)
    (hR : 3*(D+2*G.q) + 2*E ≤ R)
    {K : ℝ} (hK : fullCells G t (zone I R) ≤ K * (r:ℝ)^d.toNat) :
    ∑ z ∈ A, realProb d X z ≤
      (sparseMass G t X + K * densityCap G U) * (r:ℝ)^d.toNat := by
  refine (near_mass G hu hb ht hX hA hI hR).trans ?_
  rw [add_mul,mul_right_comm K]
  exact add_le_add (le_mul_of_one_le_right (sparseMass_nn G t X)
    (one_le_pow₀ (by exact_mod_cast hr))) (mul_le_mul_of_nonneg_right hK (densityCap_pos G hu).le)

/-- Sum the profile of the union of nonfull cubes directly against
the mark distribution at distances measured in base widths. -/
theorem base_decay_mass (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0) :
    count (bare (d := d)) (defects (d := d) X) (seedBaseProfile G t) ≤
      2*(sparseMass G t X + 25^d.toNat * P G U t X * densityCap G U) := by
  let A := (N G t).biUnion (cube G.q)
  have hn := sparseMass_nn G t X
  have hd := densityCap_pos G hu
  have hp : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  by_cases ha : A.Nonempty
  · simp only [count,seedBaseProfile,decay,show ((N G t).biUnion (cube G.q)).Nonempty from ha,
      ite_true]
    refine shell_mass (n := d.toNat) G.grid.positive (by positivity) (torusDist A)
      (realProb d X) (fun z _ => realProb_nonneg z) ?_
    intro r hr
    have hs : A ⊆ zone (N G t) G.q := by
      intro z hz
      obtain ⟨y,hy,hzy⟩ := Finset.mem_biUnion.mp hz
      exact in_zone.mpr ⟨y,hy,(torusMaxDist_lt_of_mem_cube G.grid.positive
        (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) hzy (self_mem_cube G.grid.positive y)).le⟩
    have hrq : G.q ≤ r*G.q := Nat.le_mul_of_pos_left _ hr
    refine growing_mass G hu hb ht hX hr (D := r*G.q) (R := 11*r*G.q) ?_ hs ?_ ?_
    · intro z hz
      obtain ⟨y,hy,he⟩ := exists_mem_torusDist ha z
      exact in_zone.mpr ⟨y,hy,he ▸ (Finset.mem_filter.mp hz).2⟩
    · rw [mul_assoc 11]
      omega
    have h := zone_bound G hu t X (w := 12) (zone_mono hs
      (show 11*r*G.q + G.q ≤ 12*r*G.q by rw [mul_assoc 11,mul_assoc 12]; omega)) hr
    norm_num only [Nat.cast_ofNat,show 2*(12:ℝ)+1 = 25 by norm_num] at h
    exact h
  have h : seedBaseProfile G t = fun _ => 0 := by
    funext z
    exact ite_eq_right ha
  rw [h]
  simp only [count,zero_mul,Finset.sum_const_zero]
  positivity

end FromZero.Contours
