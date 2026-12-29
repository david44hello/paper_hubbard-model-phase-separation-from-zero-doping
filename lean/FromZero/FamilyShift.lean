-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalRemoval
public import FromZero.RemovalBounds
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Clean
variable {d : Dim} {L r : ℕ} [NeZero L] {U C₀ ε : ℝ}
    {s : Match.Seeds (V d L)} {Z : Potential d L}

lemma shift_zero (s : Match.Seeds (V d L)) (ψ : Vec d L) :
    shift (d := d) s ψ 0 = 0 := by
  simp [shift,expect]

/-- Sum the local removal estimate over a family with a uniform site
norm bound. Only nonzero terms require a bound on the local losses. -/
lemma shift_total_le_of_site_bound (hs : s.bounded) (ψ : Vec d L)
    {A : Family d L} (hl : Local A) {q : Bool}
    (hd : ∀ Q, q = true → Commute (A Q) (localDoublons (d := d) Q))
    (p : V d L → ℝ) (hp : ∀ x, 0 ≤ p x) {B : ℝ}
    (hw : ∀ x : V d L, (∑ Q : SetOfSites d L,
      if x ∈ Q then onorm (d := d) (A Q) else 0) ≤ B)
    (hb : ∀ Q : SetOfSites d L, A Q ≠ 0 →
      avg (d := d) ψ (fun X => rowLoss (d := d) s Q q X + 2 * hitCost (d := d) s Q X) ≤
        ∑ x ∈ Q, p x) :
    shift (d := d) s ψ (total A) ≤ B * (∑ x, p x) := by
  rw [total,shift_sum]
  calc
    _ ≤ ∑ Q : SetOfSites d L, onorm (d := d) (A Q) * ∑ x ∈ Q, p x := by
      refine Finset.sum_le_sum fun Q _ => ?_
      by_cases h0 : A Q = 0
      · simp [h0,shift_zero,onorm]
      exact (shift_local (d := d) (q := q) hs (hl Q).2.1 (hl Q).2.2 (hd Q) ψ).trans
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
theorem family_shift (hs : s.bounded) (hu : 4 ≤ U) (hr : 3 ≤ r) (hc : 0 < C₀)
    (he : ε ∈ Set.Icc (0:ℝ) 1) (hz : Z.good U C₀ ε r) (ψ : Vec d L)
    (f g : V d L → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hb : ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
      avg (d := d) ψ (fun X => rowLoss (d := d) s Q q X + 2 * hitCost (d := d) s Q X) ≤
        ∑ x ∈ Q, (f x + if q then 0 else g x)) :
    shift (d := d) s ψ (total (Z.short + Z.tail)) ≤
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
  have hshort : shift (d := d) s ψ (total Z.short) ≤
      (Circuit.shortSupportCap d : ℝ) * C₀ * (∑ x, f x) := by
    refine shift_total_le_of_site_bound (q := true) hs ψ hl
      (fun Q _ => (ha Q).2.2.1) f hf ?_ ?_
    · intro x
      simpa only [zero_mul,Real.exp_zero,one_mul] using weight_at hweight x
    · intro Q hn
      have hQ := hsup Q hn
      simpa using hb Q ⟨hQ.1.trans hr,hQ.2⟩ true
  have htail : shift (d := d) s ψ (total Z.tail) ≤
      ε * exchangeJ U * (∑ x, (f x + g x)) := by
    refine shift_total_le_of_site_bound (q := false) hs ψ ht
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
  rw [Assemble.sum_total,shift_add,add_mul,one_mul,add_assoc]
  exact add_le_add hshort
    (htail.trans (add_le_add (mul_le_of_le_one_left hF hε) le_rfl))

end Clean

end FromZero
