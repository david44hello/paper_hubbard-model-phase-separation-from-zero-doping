-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BallUnion
public import FromZero.ProfilePairs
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

lemma corner_base (hx : x ∈ G.centers i) : x ∈ corners d L G.q :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j =>
    (dvd_mul_left G.q (G.mult i)).trans ((Finset.mem_filter.mp hx).2 j)⟩

lemma support_self (hi : i ≤ G.k) (hx : x ∈ G.centers i) :
    x ∈ G.support i x := by
  have hc := corner_base G hx
  have hmem : x ∈ G.baseSet i x := by
    rw [block_membership G hi hx]
    exact Finset.mem_filter.mpr ⟨hc,self_mem_cube (side_pos G i) x⟩
  have hp := G.grid.onCube x hc x (self_mem_cube G.grid.positive x)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne_of_gt ?_⟩
  exact (lt_of_lt_of_le (by positivity) hp).trans_le
    (Finset.single_le_sum (f := fun a => G.grid.χ a x ^ 2) (fun _ _ => sq_nonneg _) hmem)

lemma support_near (hi : i ≤ G.k) (hx : x ∈ G.centers i)
    {z : V d L} {r : ℕ} (h : torusDist (G.support i x) z ≤ r * G.q) :
    torusMaxDist z x ≤ r * G.q + 3 * G.sideAt i := by
  obtain ⟨y,hy,he⟩ := exists_mem_torusDist ⟨x,support_self G hi hx⟩ z
  rw [he] at h
  exact (Whitney.torusMaxDist_triangle z y x).trans (Nat.add_le_add h (support_ball G hi hx hy))

lemma profile_overlap (hi : i ≤ G.k) {S : SetOfSites d L} (hs : S ⊆ G.centers i)
    (z : V d L) {r : ℕ} (hr : 1 ≤ r) :
    ((S.filter fun a => torusDist (G.support i a) z ≤ r*G.q).card:ℝ) ≤
      11^d.toNat * (r:ℝ)^d.toNat := by
  have hsub : (S.filter fun a => torusDist (G.support i a) z ≤ r * G.q) ⊆
      (G.centers i).filter fun a => torusMaxDist z a ≤ (r+3) * G.sideAt i := by
    intro a ha
    obtain ⟨ha,hd⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨hs ha,(support_near G hi (hs ha) hd).trans ?_⟩
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (G.positive i))) _
  rw [← mul_pow]
  exact_mod_cast ((Finset.card_le_card hsub).trans (centers_ball G hi z (r+3))).trans
    (Nat.pow_le_pow_left (show 2*(r+3)+3 ≤ 11*r by omega) d.toNat)

def profileMass (X : Occupation d L) (i : ℕ) (S : SetOfSites d L) :=
  ∑ a ∈ S, count (bare (d := d)) (defects (d := d) X) (profile G i a)

def overlapFactor (d : Dim) : ℝ := 2 * 11^d.toNat

/-- Sum the decays on pairs of centers and sites. One power r^d
pays for the overlap of the supports and the other for the growth
of the mass on their union. -/
theorem profile_mass (hi : i ≤ G.k) {S : SetOfSites d L} (hs : S ⊆ G.centers i)
    {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ r : ℕ, 1 ≤ r →
      ∑ z ∈ zone S (r*G.q + 3*G.sideAt i), realProb d X z ≤ C * (r:ℝ)^d.toNat) :
    profileMass G X i S ≤ overlapFactor d * C := by
  let m (a z : V d L) := torusDist (G.support i a) z
  unfold overlapFactor
  rw [mul_assoc]
  refine le_trans ?_ (pair_shell (n := d.toNat) (T := Finset.univ) G.grid.positive m
    (realProb d X) realProb_nonneg (by positivity) hC
    (fun _ hr z _ => profile_overlap G hi hs z hr) ?_)
  · refine Finset.sum_le_sum fun a ha => ?_
    have h : (G.support i a).Nonempty := ⟨a,support_self G hi (hs ha)⟩
    simp only [count,profile,decay,h,ite_true,m,realProb,le_refl]
  intro r hr
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => realProb_nonneg _)) (hv r hr)
  intro z hz
  obtain ⟨_,a,ha,hd⟩ := Finset.mem_filter.mp hz
  exact in_zone.mpr ⟨a,ha,support_near G hi (hs ha) hd⟩

lemma all_profiles (hi : i ≤ G.k) (X : Occupation d L)
    {S : SetOfSites d L} (hs : S ⊆ G.centers i) :
    profileMass G X i S ≤ overlapFactor d * ∑ z, realProb d X z := by
  refine profile_mass G hi hs (Finset.sum_nonneg fun z _ => realProb_nonneg z) ?_
  intro r hr
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => realProb_nonneg _)).trans ?_
  exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => realProb_nonneg _)
    (one_le_pow₀ (by exact_mod_cast hr))

end FromZero.Contours
