-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ContourAlgebra
public import FromZero.ContourBox
public import FromZero.ContourIso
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


lemma previous_margin (hb : 0 < b) (i : ℕ) :
    Layout.margin b i + Layout.gap b (i+1) ≤ Layout.mid b (i+1) := by
  have h : 0 ≤ (1/2:ℝ)^i * b := by positivity
  simp only [Layout.mid,Layout.prior,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    Layout.margin,Layout.gap,pow_succ]
  linarith only [h]

lemma outer_window (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hX : amp G U b c t X ≠ 0) (hi : i ≤ G.k)
    (hx : x ∈ G.centers i) (h : G.tag t i x = .neither) :
    u G U X i x ≤ 1-Layout.mid b i ∨ 2+Layout.mid b i ≤ u G U X i x := by
  have he := factor_ne_zero G hX hi hx
  rw [h] at he
  change Real.sin (G.angle U b c i false (u G U X i x)) ≠ 0 at he
  by_contra! hbad
  let v := u G U X i x
  let z := max (1-Layout.mid b i-v) (v-2-Layout.mid b i)
  have hz : z ≤ 0 := max_le (by unfold v; linarith only [hbad.1])
    (by unfold v; linarith only [hbad.2])
  have hg := (mid_bound hb i).2.1
  have h₀ : G.angle U b c i false v = 0 := by
    change (if z ≤ Layout.gap b i / 12 then _ else _) = _
    rw [ite_eq_left (show z ≤ Layout.gap b i / 12 by linarith)]
    change G.noise U b c i * (max 0 z / (Layout.gap b i / 12)) = 0
    rw [max_eq_left hz,zero_div,mul_zero]
  exact he (by rw [show u G U X i x = v from rfl,h₀,Real.sin_zero])

lemma count_partition (t : G.Record) (Q : SetOfSites d L) :
    fullCells G t Q + sparseCells G t Q = Q.card := by
  rw [fullCells,sparseCells,add_comm,← Nat.cast_add,Finset.card_sdiff_add_card_inter]

theorem area_from_mass (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hX : amp G U b c t X ≠ 0)
    (hi : i+1 ≤ G.k) (hx : x ∈ G.centers (i+1)) (h : G.tag t (i+1) x = .neither)
    (hv : 1/2 ≤ u G U X (i+1) x)
    (hm : boundedMass G U (Layout.margin b i) t X (i+1) x) :
    areaRate d * Layout.gap b (i+1) * (G.mult (i+1) : ℝ)^(d.toNat-1) ≤
      pay G U t X (G.baseSet (i+1) x) := by
  let Q := G.baseSet (i+1) x
  have h₁ := outer_window G hb hX hi hx h
  have h₂ := pay_nonnegative G hu t X Q
  obtain ⟨h₃,h₄⟩ := margin_range hb i
  have he := mixed_product (show 0 ≤ fullCells G t Q by unfold fullCells; positivity)
    (show 0 ≤ sparseCells G t Q by unfold sparseCells; positivity)
    (count_partition G t Q) h₃ h₄ h₂ (previous_margin hb.1 i) hm.1 hm.2 h₁ hv
  have hq : (Q.card:ℝ) = (G.mult (i+1):ℝ)^d.toNat := by
    unfold Q
    rw [block_size G hi,Nat.cast_pow]
  rw [hq] at he
  have hc : x ∈ G.centers 0 := by
    rw [base_corners]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun l =>
      (dvd_mul_left G.q (G.mult (i+1))).trans ((Finset.mem_filter.mp hx).2 l)⟩
  have hd : G.mult (i+1) * G.q ≤ L := Nat.le_of_dvd (NeZero.pos L) (level_dvd G hi)
  exact area_bound d (by exact_mod_cast G.positive (i+1)) h₂ he (contour_iso G hu t X hd hc)

end FromZero.Contours
