-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BallIso
public import FromZero.ProfileOverlap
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

def nonfullSet (t : G.Record) (i : ℕ) := (G.centers i).filter (nonfull G t i)

lemma ball_overlap (hi : i ≤ G.k) {S : SetOfSites d L} (hs : S ⊆ G.centers i)
    (p : V d L → ℝ) (hp : ∀ z, 0 ≤ p z) :
    ∑ a ∈ S, ∑ z ∈ ball G i a, p z ≤ 43^d.toNat * ∑ z ∈ G.centers 0, p z := by
  simp only [ball,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hp z)
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter
    (fun a => torusMaxDist z a ≤ 20 * G.sideAt i) hs)).trans (centers_ball G hi z 20)

lemma union_count (t : G.Record) (S : SetOfSites d L) (i : ℕ) :
    fullCells G t (zone S (20*G.sideAt i)) ≤
      ∑ a ∈ S, fullCells G t (ball G i a) := by
  have h : zone S (20*G.sideAt i) ∩ F G t ⊆ S.biUnion (fun a => ball G i a ∩ F G t) := by
    intro z hz
    obtain ⟨h,hf⟩ := Finset.mem_inter.mp hz
    obtain ⟨a,ha,hza⟩ := in_zone.mp h
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf).1,hza⟩,hf⟩⟩
  unfold fullCells
  exact_mod_cast (Finset.card_le_card h).trans Finset.card_biUnion_le

def zoneFactor (d : Dim) : ℝ := (isoFactor d + 1) * 43^d.toNat

lemma factor_large (d : Dim) : (43:ℝ)^d.toNat ≤ zoneFactor d :=
  le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left
    (show 0 ≤ isoFactor d by unfold isoFactor; positivity))

theorem near_zone (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) :
    fullCells G t (zone (nonfullSet G t i) (20*G.sideAt i)) ≤
      zoneFactor d / Layout.gap b i * G.mult i * P G U t X := by
  obtain ⟨p,hp,hle,htotal⟩ := Record.exists_pay_price (G := G) hu t X
  have hgap := (mid_bound hb i).2.1
  have hP : 0 ≤ P G U t X := pay_nonnegative G hu t X _
  have hK : 0 ≤ isoFactor d := by unfold isoFactor; positivity
  let S := nonfullSet G t i
  have hsub : S ⊆ G.centers i := Finset.filter_subset _ _
  have h : Layout.gap b i * fullCells G t (zone S (20 * G.sideAt i)) ≤
      isoFactor d * (G.mult i:ℝ) * (43^d.toNat * P G U t X) := by
    refine (mul_le_mul_of_nonneg_left (union_count G t S i) hgap.le).trans ?_
    rw [← htotal]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ball_overlap G hi hsub p hp) (by positivity))
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    exact ball_price G hu hb ht hX hi (hsub ha) (Finset.mem_filter.mp ha).2 p hp hle
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' hgap]
  refine h.trans ?_
  unfold zoneFactor
  linarith only [show 0 ≤ (43:ℝ)^d.toNat * G.mult i * P G U t X by positivity]

end FromZero.Contours
