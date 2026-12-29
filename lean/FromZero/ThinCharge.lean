-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.VoidBoundary
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

def richSize (U b : ℝ) :=
  (1-2*b) * (rhoStarConst d * G.scale U G.k ^ d.toNat)

def smallCells (s : G.Record) (X : Occupation d L) (U : ℝ) (z : V d L) :=
  (if z ∈ F G s ∩ thick G (N G s) (G.mult G.k)
    then 3*(rhoStarConst d * G.scale U 0 ^ d.toNat) else 0) +
    (if z ∈ mixed G s then n G X 0 z else 0) +
    (if z ∈ occupied G s then n G X 0 z else 0) +
    (if z ∈ voids G s then n G X 0 z else 0)

lemma smallCells_pos (hu : 0 < U) (s : G.Record) (X : Occupation d L) (z : V d L) :
    0 ≤ smallCells G s X U z := by
  have hp := Sec1.rhoStarConst_pos d
  have hs := unit_volume_pos G hu 0
  have hn := n_nonnegative G X 0 z
  unfold smallCells
  repeat' first | apply add_nonneg | apply ite_nonneg
  all_goals positivity

lemma in_base {a z : V d L} (ha : a ∈ G.centers G.k) (hz : z ∈ G.baseSet G.k a) :
    z ∈ G.centers 0 ∧ z ∈ cube (G.sideAt G.k) a := by
  rwa [block_membership G le_rfl ha,Finset.mem_filter,← base_corners] at hz

lemma nonfull_near (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : s ∈ leaves G) (hx : amp G U b c₅ s X ≠ 0) {a : V d L}
    (ha : a ∈ G.centers G.k) (hf : G.tag s G.k a ≠ .full) :
    G.baseSet G.k a ⊆ thick G (N G s) (G.mult G.k) := by
  have hn : ¬G.baseSet G.k a ⊆ F G s :=
    fun h => hf (all_full G hu hb hs hx le_rfl ha (top_read G hs ha) h)
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hn
  obtain ⟨hc,hiy⟩ := in_base G ha hy
  have hyN : y ∈ N G s := by
    by_contra hh
    exact hy' (Finset.mem_sdiff.mpr ⟨hc,hh⟩)
  intro z hz
  obtain ⟨hz',hiz⟩ := in_base G ha hz
  exact Finset.mem_filter.mpr ⟨hz', y,hyN, (Whitney.torusMaxDist_lt_of_mem_cube
    (side_pos G _) (Nat.le_of_dvd (NeZero.pos _) G.fits) hiz hiy).le⟩

lemma nonfull_charge (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : s ∈ leaves G) (hx : amp G U b c₅ s X ≠ 0) {a : V d L}
    (ha : a ∈ G.centers G.k) (hf : G.tag s G.k a ≠ .full) :
    n G X G.k a ≤ ∑ z ∈ G.baseSet G.k a, smallCells G s X U z := by
  have hbal := block_balance G hu hb hx hs le_rfl ha (top_read G hs ha)
  rw [n_subdivision G G.k a]
  apply le_trans _ (add_le_of_nonpos_right hbal)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  have ht := nonfull_near G hu hb hs hx ha hf hz
  have hn := n_nonnegative G X 0 z
  have hc := in_some_class G s (in_base G ha hz).1
  unfold smallCells imbalance
  simp only [Finset.mem_inter,ht,and_true]
  by_cases he : z ∈ F G s
  · rw [ite_eq_left he,ite_eq_left he]
    split_ifs <;> linarith
  rw [ite_eq_right he,ite_eq_right he]
  rcases hc.resolve_left he with h|h|h <;> rw [ite_eq_left h] <;> split_ifs <;> linarith

lemma full_rich (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) {a : V d L}
    (ha : a ∈ G.centers G.k) (hf : G.tag s G.k a = .full) :
    richSize G U b ≤ n G X G.k a := by
  have h := factor_ne_zero G hx le_rfl ha
  rw [hf] at h
  have h' := (full_angle_window G (U := U) (c₅ := c₅) (i := G.k)
    (v := u G U X G.k a) hb h).1
  have hm : Layout.margin b G.k ≤ 2*b :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hb.1.le
  exact (le_div_iff₀ (mul_pos (Sec1.rhoStarConst_pos d)
    (pow_pos (unit_volume_pos G hu _) _))).mp ((sub_le_sub_left hm 1).trans h')

/-- This charges all real holes in blocks below the threshold, as well as
the excess over the cap on blocks above it, to the same system of costs. -/
theorem top_charge (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : s ∈ leaves G) (hx : amp G U b c₅ s X ≠ 0) {a : V d L}
    (ha : a ∈ G.centers G.k) :
    let r := n G X G.k a
    let H := richSize G U b
    let p := ∑ z ∈ G.baseSet G.k a, smallCells G s X U z
    (r < H → r ≤ p) ∧ r ≤ (if H ≤ r then 3*(rhoStarConst d * G.scale U G.k ^ d.toNat)
      else 0) + p := by
  dsimp only
  have hp := Finset.sum_nonneg (s := G.baseSet G.k a) fun z _ => smallCells_pos G hu s X z
  by_cases hf : G.tag s G.k a = .full
  · have h := full_rich G hu hb hx ha hf
    rw [ite_eq_left h]
    exact ⟨fun h' => (not_lt.mpr h h').elim,
      (full_count G hu hb hx le_rfl ha hf).trans (le_add_of_nonneg_right hp)⟩
  have h := nonfull_charge G hu hb hs hx ha hf
  refine ⟨fun _ => h, h.trans (le_add_of_nonneg_left ?_)⟩
  have hρ := Sec1.rhoStarConst_pos d
  have hℓ := unit_volume_pos G hu G.k
  split <;> positivity

end FromZero
