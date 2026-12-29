-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafDebits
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

/-- A pair of nonnegative site prices with a bound on their
contribution to the expected energy at this read. -/
def pays (U ε C₀ : ℝ) (r : ℕ) (X : Occupation d L)
    (f : Occupation d L → ℝ) (B : ℝ) :=
  ∃ a e : V d L → ℝ, (∀ y, 0 ≤ a y) ∧ (∀ y, 0 ≤ e y) ∧
    priceBySite (d := d) U ε C₀ a e ≤ B ∧
    ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
      ∀ Y, changes (d := d) Q q X Y → f Y ≤ ∑ y ∈ Q, (a y + if q then 0 else e y)

lemma pays_zero (U ε C₀ : ℝ) (r : ℕ) (X : Occupation d L) :
    pays (d := d) U ε C₀ r X (fun _ => 0) 0 := by
  exact ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl, fun _ => le_rfl,
    by simp [priceBySite],by simp⟩

variable {f g : Occupation d L → ℝ}

lemma pays.scale (h : pays (d := d) U ε C₀ r X f A) {t : ℝ} (ht : 0 ≤ t) :
    pays (d := d) U ε C₀ r X (fun Y => t * f Y) (t * A) := by
  obtain ⟨a,e,ha,he,hp,h⟩ := h
  refine ⟨fun y => t * a y,fun y => t * e y,fun y => mul_nonneg ht (ha y),
    fun y => mul_nonneg ht (he y),?_,?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp ht)
    simp only [priceBySite,← Finset.mul_sum]
    ring
  intro Q hQ q Y hY
  refine (mul_le_mul_of_nonneg_left (h Q hQ q Y hY) ht).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by cases q <;> simp [mul_add]

lemma pays.add (h : pays (d := d) U ε C₀ r X f A)
    (h' : pays (d := d) U ε C₀ r X g B) :
    pays (d := d) U ε C₀ r X (fun Y => f Y + g Y) (A+B) := by
  obtain ⟨a,e,ha,he,hp,h⟩ := h
  obtain ⟨a',e',ha',he',hp',h'⟩ := h'
  refine ⟨fun y => a y + a' y,fun y => e y + e' y,fun y => add_nonneg (ha y) (ha' y),
    fun y => add_nonneg (he y) (he' y),?_,?_⟩
  · refine le_trans (le_of_eq ?_) (add_le_add hp hp')
    simp only [priceBySite,Finset.sum_add_distrib]
    ring
  intro Q hQ q Y hY
  refine (add_le_add (h Q hQ q Y hY) (h' Q hQ q Y hY)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  cases q <;> simp
  ring

lemma pays.weaken (h : pays (d := d) U ε C₀ r X f A) (hab : A ≤ B)
    (hg : ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
      ∀ Y, changes (d := d) Q q X Y → g Y ≤ f Y) :
    pays (d := d) U ε C₀ r X g B := by
  obtain ⟨a,e,ha,he,hp,h⟩ := h
  exact ⟨a,e,ha,he,hp.trans hab,fun Q hQ q Y hY => (hg Q hQ q Y hY).trans (h Q hQ q Y hY)⟩

lemma pathBill_nn (G : Layout d L) (hu : 0 < U) (he : 0 ≤ ε)
    (j : ℕ) (x : V d L) (X : Occupation d L) : 0 ≤ pathBill G U ε j x X := by
  obtain ⟨hJ,hN⟩ := paths_nn G j x X
  exact mul_nonneg (sq_nonneg _) (add_nonneg hJ
    (mul_nonneg (mul_nonneg he (div_nonneg (by norm_num) hu.le)) hN))

lemma main_pays (hu : 4 ≤ U) (hc : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 < M) (hk : 0 < K) (h : profileControl r M K G)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hr : 3 ≤ r)
    (hg : Prescribed G) (hj : j ≤ G.k) (hx : x ∈ G.centers j)
    (ha : allowed (defects (d := d) X)) (hs : readyAt G r U b c M S j) :
    let α := mainAngle G U b c j x
    pays (d := d) U ε C₀ r X (fun Y => (α X - α Y)^2)
      (responseWeight G U b c j x X *
        mainBill G U ε (geomConst d r M C₀) (pathConst d r M K C₀ S) j x X) := by
  intro α
  have hu' : 0 < U := by linarith
  have hp := response_nonneg G U b c j x X
  by_cases hv : u G U X j x < 1/2 ∨ 4 < u G U X j x
  · have h₁ := geom_pos d hr hm hc
    have h₂ := path_pos d r hm hk hc S
    have h₃ := unit_volume_pos G hu' j
    have h₄ := pathBill_nn G hu' hε.1 j x X
    refine (pays_zero U ε C₀ r X).weaken (mul_nonneg hp ?_) ?_
    · unfold mainBill
      split <;> positivity
    intro Q hQ q Y hY
    have h' := mainAngle_flat hu' hb hg h hj hx ha hs hv Q hQ q Y hY
    rw [sub_sq_comm]
    simpa only [ite_self,add_zero,Finset.sum_const_zero] using h'
  push Not at hv
  have hα : 0 ≤ geomRate d M := by unfold geomRate; positivity
  have hβ : 0 ≤ pathRate d M (responseBound d r M (S+1)) := by unfold pathRate; positivity
  refine ⟨_,_,base_nn ha r G j x hp hα hβ,tail_nn ha r G j x hp hβ,?_,?_⟩
  · rw [mainBill,ite_eq_left hv.1]
    unfold pathBill
    rw [← mul_assoc (pathConst _ _ _ _ _ _)]
    exact site_arithmetic hu hc hε hm hk h hj hx ha hs.1 hs.2.1 hv.2 hp S
  intro Q hQ q Y hY
  dsimp only
  rw [sub_sq_comm]
  exact mainAngle_sites hu' hg h hm hj hx ha hs Q hQ q Y hY

end FromZero.Record
