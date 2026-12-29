-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Prescribed
public import ExactHubbard.Effective
public import WeakExchange.GridBuild
public import WeakExchange.GridBuild1D
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys

namespace Variation

/-- Offsets meeting either transition of the periodic ramp, enlarged by
one lattice site on each side to cover both endpoints of a changing bond. -/
def faceOffsets (L b r : ℕ) : Finset ℕ :=
  (Finset.range (r + 1) ∪ Finset.Ico (b - r - 1) (b + r + 1)) ∪
    Finset.Ico (L - r - 1) L

def band1D (L b r : ℕ) [NeZero L] (a : ZMod L) : Finset (ZMod L) :=
  Finset.univ.filter fun x => (x - a).val ∈ faceOffsets L b r

/-- In the direction of the changing bond we use the two transition
bands. In every other direction we need only the support of the ramp. -/
def faceBand (d : Dim) (L b r : ℕ) [NeZero L] (a : V d L) (j : Fin d.toNat) :
    Finset (V d L) :=
  Fintype.piFinset
    (Function.update (fun i : Fin d.toNat => supp1D L b r (a i))
      j (band1D L b r (a j)))

variable {d : Dim} {L q b r : ℕ} [NeZero L]

lemma card_faceOffsets (L b r : ℕ) :
    (faceOffsets L b r).card ≤ 4 * (r + 1) := by
  unfold faceOffsets
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  rw [Finset.card_range, Nat.card_Ico, Nat.card_Ico]
  omega

lemma card_band1D (b r : ℕ) (a : ZMod L) :
    (band1D L b r a).card ≤ 4 * (r + 1) := by
  refine le_trans (Finset.card_le_card_of_injOn
    (fun x : ZMod L => (x - a).val) (t := faceOffsets L b r) ?_ ?_)
    (card_faceOffsets L b r)
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x _ y _ he
    exact sub_left_inj.mp (ZMod.val_injective L he)

/-- Away from the enlarged transitions a neighbor belongs to the
same constant part of the ramp. -/
private lemma rampIndex_eq_of_notMem {u v : ZMod L}
    (hstep : v = u + 1 ∨ u = v + 1)
    (hu : u.val ∉ faceOffsets L b r) :
    rampIndex L b r v = rampIndex L b r u := by
  have hfar : r < u.val ∧ u.val + 1 < L - r ∧
      (u.val + 1 < b - r ∨ b + r < u.val) := by
    have hlt := u.val_lt
    simp only [faceOffsets, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hu
    omega
  obtain ⟨hlo,hhi,hgap⟩ := hfar
  have hL : 1 < L := by omega
  have h1 : (1 : ZMod L).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hL]
  have hv : u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1 := by
    rcases hstep with h | h
    · have he : v.val = u.val + 1 := by
        rw [h, ZMod.val_add_of_lt (by rw [h1]; omega), h1]
      omega
    · have he : v = u - 1 := by rw [h, add_sub_cancel_right]
      have he' : v.val = u.val - 1 := by
        rw [he, ZMod.val_sub (by rw [h1]; omega), h1]
      omega
  unfold rampIndex
  dsimp only
  rw [ite_eq_right (show ¬ v.val < r by omega),
    ite_eq_right (show ¬ u.val < r by omega)]
  rcases hgap with hin | hout
  · rw [ite_eq_left (show v.val < b - r by omega),
      ite_eq_left (show u.val < b - r by omega)]
  · rw [ite_eq_right (show ¬ v.val < b - r by omega),
      ite_eq_right (show ¬ u.val < b - r by omega),
      ite_eq_right (show ¬ v.val < b + r by omega),
      ite_eq_right (show ¬ u.val < b + r by omega),
      ite_eq_left (show v.val < L - r by omega),
      ite_eq_left (show u.val < L - r by omega)]

lemma mem_band1D_of_ne {a x y : ZMod L}
    (hstep : y = x + 1 ∨ x = y + 1)
    (hne : blockCutoff1D L q b a y ≠ blockCutoff1D L q b a x) :
    x ∈ band1D L b (q / 4) a := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  by_contra hoff
  have hs : y - a = (x - a) + 1 ∨ x - a = (y - a) + 1 := by
    rcases hstep with h | h
    · left
      rw [h]
      abel
    · right
      rw [h]
      abel
  apply hne
  unfold blockCutoff1D
  rw [rampIndex_eq_of_notMem hs hoff]

lemma card_faceBand (hb : 2 * r < b) (hL : b + 2 * r < L)
    (a : V d L) (j : Fin d.toNat) :
    (faceBand d L b r a j).card ≤
      4 * (r + 1) * (b + 2 * r) ^ (d.toNat - 1) := by
  unfold faceBand
  rw [Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self]
  have hrest (i : Fin d.toNat) (hi : i ∈ Finset.univ.erase j) :
      (Function.update (fun k : Fin d.toNat => supp1D L b r (a k))
        j (band1D L b r (a j)) i).card = b + 2 * r := by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact card_supp1D hb hL (a i)
  rw [Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (card_band1D b r (a j))

/-- A changing product has a changing factor in the bond direction.
Every transverse factor must be supported at both endpoints. -/
lemma variationSet_subset (hlt : b < L) (a : V d L) :
    variationSet (d := d) (blockCutoff d L q b a) ⊆
      Finset.univ.biUnion (faceBand d L b (q / 4) a) := by
  intro x hx
  obtain ⟨y,hxy,hne⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨_,j,hj⟩ := hxy
  have hstep : y j = x j + 1 ∨ x j = y j + 1 := by
    rcases hj with h | h
    · left
      simp [h]
    · right
      simp [h]
  have hother (i : Fin d.toNat) (hi : i ≠ j) : y i = x i := by
    rcases hj with h | h <;> simp [h, Pi.single_eq_of_ne hi]
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,?_⟩
  rw [faceBand, Fintype.mem_piFinset]
  intro i
  by_cases hij : i = j
  · subst i
    rw [Function.update_self]
    refine mem_band1D_of_ne (q := q) hstep ?_
    intro he
    apply hne
    unfold blockCutoff
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = j
    · subst k
      exact he
    · rw [hother k hk]
  · rw [Function.update_of_ne hij]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro hr
    have hx0 : blockCutoff1D L q b (a i) (x i) = 0 := by
      rw [blockCutoff1D, ite_eq_right (by omega : ¬ L ≤ b), hr, trigRamp_zero]
    have hy0 : blockCutoff1D L q b (a i) (y i) = 0 := by
      rw [hother i hij, hx0]
    have hpx : blockCutoff d L q b a x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hx0
    have hpy : blockCutoff d L q b a y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hy0
    exact hne (hpy.trans hpx.symm)

/-- Surface count retaining the integer transition radius. -/
theorem card_blockCutoff (hb : 2 * (q / 4) < b)
    (hL : b + 2 * (q / 4) < L) (a : V d L) :
    (variationSet (d := d) (blockCutoff d L q b a)).card ≤
      d.toNat * (4 * (q / 4 + 1) * (b + 2 * (q / 4)) ^ (d.toNat - 1)) := by
  calc
    _ ≤ (Finset.univ.biUnion (faceBand d L b (q / 4) a)).card :=
      Finset.card_le_card
        (variationSet_subset (d := d) (q := q) (b := b) (by omega) a)
    _ ≤ ∑ j : Fin d.toNat, (faceBand d L b (q / 4) a j).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin d.toNat,
        4 * (q / 4 + 1) * (b + 2 * (q / 4)) ^ (d.toNat - 1) :=
      Finset.sum_le_sum fun j _ => card_faceBand hb hL a j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Variation

variable {d : Dim} {L q b : ℕ} [NeZero L]

/-- Uniform surface bound for a single product cutoff in dimensions two
and three. This also covers the sharp cutoff when `q / 4 = 0`. -/
theorem card_variationSet_blockCutoff (hq : 0 < q) (hqb : q ≤ b)
    (h2b : 2 * b ≤ L) (a : V d L) :
    (variationSet (d := d) (blockCutoff d L q b a)).card ≤
      48 * q * b ^ (d.toNat - 1) := by
  have hb : 2 * (q / 4) < b := by omega
  have hL : b + 2 * (q / 4) < L := by omega
  have hw : 4 * (q / 4 + 1) ≤ 4 * q := by omega
  have hs : b + 2 * (q / 4) ≤ 2 * b := by omega
  have hd : d.toNat * 4 * 2 ^ (d.toNat - 1) ≤ 48 := by
    cases d <;> decide
  refine (Variation.card_blockCutoff (d := d) (q := q) hb hL a).trans ?_
  calc
    _ ≤ d.toNat * (4 * q * (2 * b) ^ (d.toNat - 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hw (Nat.pow_le_pow_left hs _))
    _ = (d.toNat * 4 * 2 ^ (d.toNat - 1)) * q * b ^ (d.toNat - 1) := by
      rw [mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q hd)

/-- Translation preserves the number of sites incident to a changing
bond. The translated profile at `x` takes its value at `x - t`. -/
lemma card_variationSet_translate (g : V d L → ℝ) (t : V d L) :
    (variationSet (d := d) (fun x => g (x - t))).card =
      (variationSet (d := d) g).card := by
  have hadd (x y : V d L) :
      (torusGraph d.toNat L).Adj (x + t) (y + t) ↔
        (torusGraph d.toNat L).Adj x y := by
    rw [add_comm x t, add_comm y t]
    simp [torusGraph, add_assoc]
  refine Finset.card_bij (fun x _ => x - t) ?_ ?_ ?_
  · intro x hx
    obtain ⟨y,hxy,hne⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,y - t,(hadd (x - t) (y - t)).mp ?_,hne⟩
    simpa only [sub_add_cancel] using hxy
  · intro x _ y _ he
    exact sub_left_inj.mp he
  · intro z hz
    obtain ⟨y,hzy,hne⟩ := (Finset.mem_filter.mp hz).2
    refine ⟨z + t,?_,add_sub_cancel_right z t⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,y + t,(hadd z y).mpr hzy,?_⟩
    simpa only [add_sub_cancel_right] using hne

variable (G : Layout d L)

/-- The prescribed squared profile satisfies the same geometric bound
at every level of the hierarchy. -/
theorem card_variationSet_profile (hg : Prescribed G)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    (variationSet (d := d) (G.χsq i a)).card ≤
      48 * G.q * G.sideAt i ^ (d.toNat - 1) := by
  have hqb : G.q ≤ G.sideAt i :=
    Nat.le_mul_of_pos_left G.q (G.positive i)
  have h2b : 2 * G.sideAt i ≤ L := by
    have htop := Nat.le_of_dvd (NeZero.pos L) hg.2.2
    have hside := Nat.le_of_dvd (side_pos G G.k) (side_dvd G hi)
    omega
  have hsub : variationSet (d := d) (G.χsq i a) ⊆
      variationSet (d := d) (blockCutoff d L G.q (G.sideAt i) a) := by
    intro x hx
    obtain ⟨y,hxy,hne⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hxy,?_⟩
    intro he
    apply hne
    rw [profile_eq G hg hi ha y, profile_eq G hg hi ha x, he]
  exact (Finset.card_le_card hsub).trans
    (card_variationSet_blockCutoff (d := d) G.grid.positive hqb h2b a)

/-- Geometric cardinality entering the rotation error of one top block. -/
theorem card_variationSet_top (hg : Prescribed G)
    {a : V d L} (ha : a ∈ G.centers G.k) :
    (variationSet (d := d) (G.χsq G.k a)).card ≤
      48 * G.q * G.sideAt G.k ^ (d.toNat - 1) :=
  card_variationSet_profile G hg le_rfl ha

theorem card_variationSet_top_real (hg : Prescribed G)
    {a : V d L} (ha : a ∈ G.centers G.k) :
    ((variationSet (d := d) (G.χsq G.k a)).card : ℝ) ≤
      48 * (G.q : ℝ) * (G.sideAt G.k : ℝ) ^ (d.toNat - 1) := by
  exact_mod_cast card_variationSet_top G hg ha

/-- Summing the surface estimate over all top blocks of any one
translated grid, expressed in base-side units. -/
theorem sum_card_variationSet_top_translate (hg : Prescribed G) (t : V d L) :
    (∑ a ∈ G.centers G.k,
      (variationSet (d := d) (fun x => G.χsq G.k a (x - t))).card) ≤
      48 * G.mult G.k ^ (d.toNat - 1) * G.q ^ d.toNat *
        (G.centers G.k).card := by
  calc
    _ ≤ ∑ _a ∈ G.centers G.k, 48 * G.q * G.sideAt G.k ^ (d.toNat - 1) := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [card_variationSet_translate (d := d) (G.χsq G.k a) t]
      exact card_variationSet_top G hg ha
    _ = _ := by
      have he : G.q ^ d.toNat = G.q ^ (d.toNat - 1) * G.q := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := WeakExchange.dim_two_le d; omega)]
      rw [Finset.sum_const, smul_eq_mul, Layout.sideAt, mul_pow, he]
      ring

theorem sum_card_variationSet_top (hg : Prescribed G) :
    (∑ a ∈ G.centers G.k, (variationSet (d := d) (G.χsq G.k a)).card) ≤
      48 * G.mult G.k ^ (d.toNat - 1) * G.q ^ d.toNat *
        (G.centers G.k).card := by
  simpa only [sub_zero] using sum_card_variationSet_top_translate G hg 0

end FromZero
