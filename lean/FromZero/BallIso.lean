-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TiledBall
public import FromZero.ZoneGrowth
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

lemma sparse_alternative (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i) (hn : nonfull G t i x) :
    Layout.gap b i * (G.mult i:ℝ)^d.toNat ≤ sparseCells G t (G.baseSet i x) ∨
    Layout.gap b i * (G.mult i:ℝ)^d.toNat ≤ pay G U t X (G.baseSet i x) := by
  cases i with
  | zero =>
    left
    obtain ⟨z,hz,hz'⟩ := has_sparse G hu hb ht hX hi hx hn
    have hh : z ∈ G.baseSet 0 x \ F G t := Finset.mem_sdiff.mpr
      ⟨hz,fun h => (Finset.mem_sdiff.mp h).2 hz'⟩
    rw [G.base,Nat.cast_one,one_pow,mul_one]
    exact (mid_bound hb 0).2.2.trans ((by norm_num : (1/8:ℝ) ≤ 1).trans
      (by exact_mod_cast (Finset.card_pos.mpr ⟨z,hh⟩ : 1 ≤ (G.baseSet 0 x \ F G t).card) :
        (1:ℝ) ≤ ((G.baseSet 0 x \ F G t).card:ℝ)))
  | succ j =>
    have htag : G.tag t (j+1) x = .neither := by
      simpa using ((tag_legal G ht hn.1).2.2).resolve_left hn.2
    have he : G.expanded t (j+1) x :=
      by_contra fun h => hn.2 (internal_full G ht hi hx hn.1 h).1
    have hm := opened_mass G hu hb ht hX hi hx he
    have hh := alternatives
      (show 0 ≤ fullCells G t (G.baseSet (j+1) x) by unfold fullCells; positivity)
      (show 0 ≤ sparseCells G t (G.baseSet (j+1) x) by unfold sparseCells; positivity)
      (count_partition G t _) (margin_range hb j).1 (previous_margin hb.1 j)
      hm.1 hm.2 (outer_window G hb hX hi hx htag)
    rwa [block_size G hi,Nat.cast_pow] at hh

def isoFactor (d : Dim) : ℝ := 3^d.toNat * 41^(d.toNat+1) + 41^d.toNat

lemma ball_algebra (d : Dim) {m n f u p γ : ℝ}
    (hm : 1 ≤ m) (hn : 0 ≤ n) (hne : n ≤ 41*m)
    (hf : 0 ≤ f) (hf' : f ≤ n^d.toNat) (hp : 0 ≤ p)
    (h : γ*m^d.toNat ≤ u ∨ γ*m^d.toNat ≤ p)
    (hi : f*u ≤ 3^d.toNat * n^(d.toNat+1) * p) :
    γ*f ≤ isoFactor d * m * p := by
  have hpos := zero_lt_one.trans_le hm
  have h₁ := pow_le_pow_left₀ hn hne (d.toNat+1)
  have h₂ := hf'.trans (pow_le_pow_left₀ hn hne d.toNat)
  rw [mul_pow,pow_succ m] at h₁
  rw [mul_pow] at h₂
  apply le_of_mul_le_mul_right _ (pow_pos hpos d.toNat)
  unfold isoFactor
  rcases h with h|h
  · have hu := mul_le_mul_of_nonneg_left h hf
    have hv := hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (by positivity)) hp)
    linarith only [hu,hv,show 0 ≤ (41:ℝ)^d.toNat * m * p * m^d.toNat by positivity]
  have hu := mul_le_mul_of_nonneg_left h hf
  have hv := (mul_le_mul_of_nonneg_right h₂ hp).trans
    (le_mul_of_one_le_right (by positivity) hm)
  linarith only [hu,hv,show 0 ≤ (3:ℝ)^d.toNat * 41^(d.toNat+1) * m * p * m^d.toNat
      by positivity]

def ball (i : ℕ) (x : V d L) :=
  (G.centers 0).filter fun z => torusMaxDist z x ≤ 20 * G.sideAt i

lemma base_ball (hi : i ≤ G.k) (hx : x ∈ G.centers i) :
    G.baseSet i x ⊆ ball G i x := by
  rw [block_membership G hi hx,ball,base_corners]
  intro z hz
  obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
  have h := torusMaxDist_lt_of_mem_cube (side_pos G _)
    (Nat.le_of_dvd (NeZero.pos L) (level_dvd G hi)) hz' (self_mem_cube (side_pos G i) x)
  exact Finset.mem_filter.mpr ⟨hz,by omega⟩

theorem ball_price (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hi : i ≤ G.k) (hx : x ∈ G.centers i) (hn : nonfull G t i x)
    (p : V d L → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hle : ∀ Q, pay G U t X Q ≤ ∑ z ∈ Q, p z) :
    Layout.gap b i * fullCells G t (ball G i x) ≤
      isoFactor d * (G.mult i:ℝ) * ∑ z ∈ ball G i x, p z := by
  have hx₀ : x ∈ G.centers 0 := by
    rw [base_corners]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j =>
      (dvd_mul_left G.q (G.mult i)).trans ((Finset.mem_filter.mp hx).2 j)⟩
  obtain ⟨m,hm,a,ha,hfit,he⟩ := tiled_ball G (r := 20*G.mult i) hx₀
  rw [mul_assoc 20] at he
  change ball G i x = _ at he
  have hc : (m:ℝ) ≤ 41*(G.mult i:ℝ) := by
    have := G.positive i
    exact_mod_cast (show m ≤ 41*G.mult i by omega)
  have hiso := contour_iso G hu t X hfit ha
  dsimp only at hiso
  rw [← he] at hiso
  have hsub := base_ball G hi hx
  refine ball_algebra d (by exact_mod_cast G.positive i) (Nat.cast_nonneg _) hc
    (by unfold fullCells; positivity) ?_ (Finset.sum_nonneg fun z _ => hp z) ?_
    (hiso.trans (mul_le_mul_of_nonneg_left (hle _) (by positivity)))
  · unfold fullCells
    rw [he,← Nat.cast_pow,← card_gridBox G.grid.positive hfit a]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  rcases sparse_alternative G hu hb ht hX hi hx hn with h|h
  · exact .inl (h.trans (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl _)))))
  exact .inr (h.trans ((hle _).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun z _ _ => hp z))))

end FromZero.Contours
