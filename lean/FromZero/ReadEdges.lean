-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadOperator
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

lemma apply_read_add (j : ℕ) (w : Mark → Occupation d L → ℝ) (ψ : Vec d L) (A B : Op d L) :
    readOp (d := d) j w ψ (A+B) = readOp (d := d) j w ψ A + readOp (d := d) j w ψ B := by
  simp only [readOp,expect,LinearMap.add_apply,inner_add_right,Complex.add_re,Finset.sum_add_distrib]
  ring

lemma apply_read_scale (j : ℕ) (w : Mark → Occupation d L → ℝ) (ψ : Vec d L) (r : ℝ) (A : Op d L) :
    readOp (d := d) j w ψ ((r:ℂ) • A) = r * readOp (d := d) j w ψ A := by
  simp only [readOp,expect,LinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,← Finset.mul_sum,mul_sub]

lemma apply_read_sum (j : ℕ) (w : Mark → Occupation d L → ℝ) (ψ : Vec d L) {ι : Type} (D : Finset ι)
    (A : ι → Op d L) :
    readOp (d := d) j w ψ (∑ i ∈ D, A i) = ∑ i ∈ D, readOp (d := d) j w ψ (A i) := by
  simp only [readOp,expect,LinearMap.sum_apply,inner_sum,Complex.re_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

lemma apply_read_zero (j : ℕ) (w : Mark → Occupation d L → ℝ) (ψ : Vec d L) :
    readOp (d := d) j w ψ 0 = 0 := by
  simp [readOp,expect]

/-- Sum the local label estimate over a family with a uniform site
norm bound. Only nonzero terms require a bound on the local losses. -/
lemma apply_read_total_le_of_site_bound (hnorm : readNorm (d := d) j w) (ψ : Vec d L)
    {A : Family d L} (hl : Local A) {q : Bool}
    (hd : ∀ Q, q = true → Commute (A Q) (localDoublons (d := d) Q))
    (p : V d L → ℝ) (hp : ∀ x, 0 ≤ p x) {B : ℝ}
    (hw : ∀ x : V d L, (∑ Q : SetOfSites d L,
      if x ∈ Q then onorm (d := d) (A Q) else 0) ≤ B)
    (hb : ∀ Q : SetOfSites d L, A Q ≠ 0 →
      avg (d := d) ψ (rowPrice (d := d) j w Q q) ≤
        ∑ x ∈ Q, p x) :
    readOp (d := d) j w ψ (total A) ≤ B * (∑ x, p x) := by
  rw [total,apply_read_sum]
  calc
    _ ≤ ∑ Q : SetOfSites d L, onorm (d := d) (A Q) * ∑ x ∈ Q, p x := by
      refine Finset.sum_le_sum fun Q _ => ?_
      by_cases h0 : A Q = 0
      · simp [h0,apply_read_zero,onorm]
      exact (read_local (d := d) (q := q) hnorm (hl Q).2.1 (hl Q).2.2 (hd Q) ψ).trans
        (mul_le_mul_of_nonneg_left (hb Q h0) (onorm_nonneg (d := d) (A Q)))
    _ = ∑ Q : SetOfSites d L, ∑ x : V d L,
        (if x ∈ Q then onorm (d := d) (A Q) else 0) * p x := by
      refine Finset.sum_congr rfl fun Q _ => ?_
      have he : Finset.univ.filter (· ∈ Q) = Q := by
        ext x
        simp
      simp only [ite_mul,zero_mul,← Finset.sum_filter,he,Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hw x) (hp x)

/-- The short family preserves the local doublon count. The additional
loss for the tail retains its full factor `ε * exchangeJ U`. -/
theorem read_family (hnorm : readNorm (d := d) j w) (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀)
    (he : ε ∈ Set.Icc (0:ℝ) 1) (hz : Z.good U C₀ ε r) (ψ : Vec d L)
    (f g : V d L → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hb : ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
      avg (d := d) ψ (rowPrice (d := d) j w Q q) ≤
        ∑ x ∈ Q, (f x + if q then 0 else g x)) :
    readOp (d := d) j w ψ (total (Z.short + Z.tail)) ≤
      ((Circuit.shortSupportCap d : ℝ)*C₀ + 1) * (∑ x, f x) +
      ε * exchangeJ U * (∑ x, g x) := by
  obtain ⟨hl,_,_,ht,_,_,ha,hrange,hw⟩ := hz
  have hu' : 0 < U := by linarith only [hu]
  have hj : exchangeJ U ≤ 1 := (div_le_one hu').mpr hu
  have hsup (Q : SetOfSites d L) (hn : Z.short Q ≠ 0) :
      Perturbation.Supported (d := d) 3 Q :=
    ⟨le_of_not_gt (fun h => hn ((ha Q).1 h)),(hl Q).1 hn⟩
  have hweight : weight 0 Z.short ≤ (Circuit.shortSupportCap d : ℝ) * C₀ := by
    refine Circuit.short_weight_le hc.le hsup ?_
    intro Q
    exact (ha Q).2.1.trans (mul_le_of_le_one_right hc.le hj)
  have hshort : readOp (d := d) j w ψ (total Z.short) ≤
      (Circuit.shortSupportCap d : ℝ) * C₀ * (∑ x, f x) := by
    refine apply_read_total_le_of_site_bound (q := true) hnorm ψ hl
      (fun Q _ => (ha Q).2.2.1) f hf ?_ ?_
    · intro x
      simpa only [zero_mul,Real.exp_zero,one_mul] using weight_at hweight x
    · intro Q hn
      have hQ := hsup Q hn
      simpa using hb Q ⟨hQ.1.trans hr,hQ.2⟩ true
  have htail : readOp (d := d) j w ψ (total Z.tail) ≤
      ε * exchangeJ U * (∑ x, (f x + g x)) := by
    refine apply_read_total_le_of_site_bound (q := false) hnorm ψ ht
      (fun _ h => by cases h) (fun x => f x + g x)
      (fun x => add_nonneg (hf x) (hg x)) hw ?_
    intro Q hn
    have hQ : Perturbation.Supported (d := d) r Q :=
      ⟨le_of_not_gt (fun h => hn (hrange Q h)),(ht Q).1 hn⟩
    simpa using hb Q hQ false
  have hε : ε * exchangeJ U ≤ 1 :=
    (mul_le_of_le_one_right he.1 hj).trans he.2
  have hF : 0 ≤ ∑ x, f x := Finset.sum_nonneg fun x _ => hf x
  rw [Finset.sum_add_distrib,mul_add] at htail
  rw [Assemble.sum_total,apply_read_add,add_mul,one_mul,add_assoc]
  exact add_le_add hshort
    (htail.trans (add_le_add (mul_le_of_le_one_left hF hε) le_rfl))

theorem read_bonds (hnorm : readNorm (d := d) j w) (hu : 4 ≤ U) (hr : 3 ≤ r) (ψ : Vec d L)
    (f : V d L → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q →
      avg (d := d) ψ (rowPrice (d := d) j w Q true) ≤
        ∑ x ∈ Q, f x) :
    readOp (d := d) j w ψ (((1:ℂ)/2) •
      ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
        bond (d := d) U x y else 0) ≤ 34 * (d.toNat:ℝ) * ∑ x, f x := by
  have hbond (x y : V d L) (ha : (torusGraph d.toNat L).Adj x y) :
      readOp (d := d) j w ψ (bond (d := d) U x y) ≤ 17 * (f x + f y) := by
    have hQ : Perturbation.Supported (d := d) r ({x,y} : SetOfSites d L) := by
      refine ⟨?_,?_⟩
      · rw [Finset.card_pair ha.ne]
        omega
      · rw [Finset.coe_insert,Finset.coe_singleton]
        exact SimpleGraph.induce_pair_connected_of_adj ha
    have hc := hb {x,y} hQ
    rw [Finset.sum_pair ha.ne] at hc
    have hl := read_local (d := d) (q := true) hnorm
      (bond_outside (d := d) U x y) (bond_electrons (d := d) U x y)
      (fun _ => bond_doublons (d := d) U x y) ψ
    refine hl.trans ((mul_le_mul_of_nonneg_left hc (onorm_nonneg (d := d) _)).trans ?_)
    exact mul_le_mul_of_nonneg_right (bond_norm (d := d) hu x y)
      (add_nonneg (hf x) (hf y))
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hhalf,apply_read_scale,apply_read_sum]
  calc
    _ ≤ (1/2 : ℝ) * (17 * ∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then f x + f y else 0) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_filter,← Finset.sum_filter,apply_read_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => hbond x y (Finset.mem_filter.mp hy).2
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (adjacent_endpoint_sum_le (d := d) f hf)
        (by norm_num : (0 : ℝ) ≤ 1/2 * 17)).trans_eq (by ring)

end FromZero.Record
