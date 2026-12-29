-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.BoundSetup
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
    {X Y : Occupation d L} {M K : ℝ}

/-- On a finite admissible set, a squared displacement bound from
one admissible point bounds the squared oscillation by four times
the same quantity. -/
private lemma finite_osc_sq_le {ι : Type} [Fintype ι]
    (β : ι → ℝ) (P : ι → Prop) (x : ι) {B : ℝ}
    (hx : P x) (hB : 0 ≤ B)
    (h : ∀ y, P y → (β y - β x)^2 ≤ B) :
    (sSup {v : ℝ | ∃ y z : ι, P y ∧ P z ∧ v = |β y - β z|})^2 ≤
      4 * B := by
  let S : Set ℝ := {v | ∃ y z : ι, P y ∧ P z ∧ v = |β y - β z|}
  have hf : S.Finite := by
    refine (Set.finite_range (fun p : ι × ι => |β p.1 - β p.2|)).subset ?_
    rintro _ ⟨y,z,_,_,rfl⟩
    exact ⟨(y,z),rfl⟩
  have hn : S.Nonempty := ⟨_,x,x,hx,hx,rfl⟩
  have hm : sSup S ∈ S := hf.isCompact.sSup_mem hn
  obtain ⟨y,z,hy,hz,he⟩ := hm
  have hdist (u : ι) (hu : P u) : |β u - β x| ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact h u hu
  have htri := abs_sub_le (β y) (β x) (β z)
  rw [abs_sub_comm (β x) (β z)] at htri
  have hpair := htri.trans (add_le_add (hdist y hy) (hdist z hz))
  change (sSup S)^2 ≤ 4 * B
  rw [he]
  refine (pow_le_pow_left₀ (abs_nonneg _) hpair 2).trans_eq ?_
  rw [← two_mul,mul_pow,Real.sq_sqrt hB]
  norm_num

/-- Lemma 5.2. Represent each compatible endpoint by a physical
change with the same defects. Preserving the local doublon count
allows the restricted oscillation to use only the main site cost. -/
theorem osc_sites {β : Occupation d L → ℝ} {a e : V d L → ℝ}
    (ha : ∀ y, 0 ≤ a y) (he : ∀ y, 0 ≤ e y) (h : coversAngle (d := d) r β X a e)
    (hn : ∀ V W, defects (d := d) V = defects (d := d) W → β V = β W)
    (hQ : Perturbation.Supported (d := d) r Q) :
    restrictedOsc (d := d) β X Q ^ 2 ≤ 4 * ∑ y ∈ Q, a y ∧
    Osc (d := d) β X Q ^ 2 ≤ 4 * ∑ y ∈ Q, (a y + e y) := by
  have hc : compatible (d := d) X X Q := ⟨fun _ _ => rfl,rfl⟩
  constructor
  · refine finite_osc_sq_le β (fun Y => restricted (d := d) X Y Q) X
      (B := ∑ y ∈ Q, a y) ⟨hc,rfl⟩ ?_ ?_
    · exact Finset.sum_nonneg fun y _ => ha y
    intro Y hY
    obtain ⟨T,hT,hd⟩ :=
      represent_change (d := d) (q := true) hY.1 (fun _ => hY.2)
    rw [← hn T Y hd]
    simpa using h Q hQ true T hT
  · refine finite_osc_sq_le β (fun Y => compatible (d := d) X Y Q) X
      (B := ∑ y ∈ Q, (a y + e y)) hc ?_ ?_
    · exact Finset.sum_nonneg fun y _ => add_nonneg (ha y) (he y)
    intro Y hY
    obtain ⟨T,hT,hd⟩ :=
      represent_change (d := d) (q := false) hY (by simp)
    rw [← hn T Y hd]
    simpa using h Q hQ false T hT

/-- Lemma 5.2. An exchange on an adjacent pair preserves the local
doublon count. Summing the two endpoint costs over ordered adjacent
pairs and retaining the factor one half gives the hopping bound. -/
theorem hop_sites {β : Occupation d L → ℝ} {a e : V d L → ℝ}
    (hr : 3 ≤ r) (ha : ∀ y, 0 ≤ a y) (h : coversAngle (d := d) r β X a e) :
    (1/2:ℝ) * (∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y ∧
        occupancy (d := d) X x ≠ 1 ∧ occupancy (d := d) X y = 1 then
      (β X - β (exchanged (d := d) X x y))^2 else 0) ≤
    2 * (d.toNat:ℝ) * ∑ y, a y := by
  have hstep (x y : V d L) (hxy : (torusGraph d.toNat L).Adj x y) :
      (β X - β (exchanged (d := d) X x y))^2 ≤ a x + a y := by
    have hQ : Perturbation.Supported (d := d) r ({x,y} : SetOfSites d L) := by
      refine ⟨?_,?_⟩
      · rw [Finset.card_pair hxy.ne]
        omega
      · rw [Finset.coe_insert,Finset.coe_singleton]
        exact SimpleGraph.induce_pair_connected_of_adj hxy
    have hb := h {x,y} hQ true _ (exchange_change (d := d) X x y)
    rw [Finset.sum_pair hxy.ne] at hb
    rw [sub_sq_comm]
    simpa using hb
  calc
    _ ≤ (1/2:ℝ) * (∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then a x + a y else 0) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Finset.sum_le_sum fun x _ => ?_
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : (torusGraph d.toNat L).Adj x y
      · rw [ite_eq_left hxy]
        split
        · exact hstep x y hxy
        · exact add_nonneg (ha x) (ha y)
      · simp [hxy]
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left (Clean.adjacent_endpoint_sum_le (d := d) a ha)
        (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

end FromZero.Record
