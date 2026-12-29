-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadLoss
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

/-- At most `4^r` configurations contribute to a row on a supported set. -/
lemma rowPrice_of_covered {X : Occupation d L} {a e : V d L → ℝ}
    (ha : ∀ x, 0 ≤ a x) (he : ∀ x, 0 ≤ e x)
    (hc : covered (d := d) r j w X a e)
    (Q : SetOfSites d L) (hQ : Perturbation.Supported (d := d) r Q) (q : Bool) :
    rowPrice (d := d) j w Q q X ≤
      (4:ℝ)^r * ∑ x ∈ Q, (a x + if q then 0 else e x) := by
  let S := Finset.univ.filter fun Y => changes (d := d) Q q X Y
  let B := ∑ x ∈ Q, (a x + if q then 0 else e x)
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ =>
    add_nonneg (ha x) (by split; exact le_rfl; exact he x)
  have hsub : S ⊆ Finset.univ.filter (fun Y => adjacentOn (d := d) Q X Y) := by
    intro Y hY
    have h : changes (d := d) Q q X Y := (Finset.mem_filter.mp hY).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩
  have hcard : (S.card : ℝ) ≤ 4^r := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((adjacent_card (d := d) Q X).trans
      (Nat.pow_le_pow_right (by decide : 0 < 4) hQ.1))
  calc
    _ = ∑ Y ∈ S, charge (d := d) j w X Y := by
      simp only [rowPrice,entryPrice,S,Finset.sum_filter]
    _ ≤ ∑ _Y ∈ S, B := by
      refine Finset.sum_le_sum fun Y hY => ?_
      exact hc Q hQ q Y (Finset.mem_filter.mp hY).2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hB

/-- Average the two site costs over the occupation basis in the fixed
particle sector. The same averaged costs work for every supported set
and both choices of the local doublon constraint. -/
theorem read_average
    {f g : Occupation d L → ℝ}
    (hcost : ∀ X, Match.allowed (defects (d := d) X) →
      ∃ a e : V d L → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ e x) ∧
        (∑ x, a x ≤ f X) ∧ (∑ x, e x ≤ g X) ∧ covered (d := d) r j w X a e)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    ∃ a e : V d L → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ e x) ∧
      (∑ x, a x ≤ 4^r * avg (d := d) ψ f) ∧ (∑ x, e x ≤ 4^r * avg (d := d) ψ g) ∧
      ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
        avg (d := d) ψ (rowPrice (d := d) j w Q q) ≤
          ∑ x ∈ Q, (a x + if q then 0 else e x) := by
  have hx (X : Occupation d L) (hn : ψ X ≠ 0) : Match.allowed (defects (d := d) X) :=
    (charge_allowed hh (by_contra fun h => hn (hψ X h))).1
  choose! A E hA hE hf hg hc using hcost
  let siteAvg (F : Occupation d L → V d L → ℝ) (x : V d L) :=
    (4:ℝ)^r * avg (d := d) ψ (fun X => F X x)
  have h4 : 0 ≤ (4:ℝ)^r := by positivity
  have hsite (F : Occupation d L → V d L → ℝ) (p : Occupation d L → ℝ)
      (hF : ∀ X, Match.allowed (defects (d := d) X) → ∀ x, 0 ≤ F X x)
      (hp : ∀ X, Match.allowed (defects (d := d) X) → (∑ x, F X x) ≤ p X) :
      (∀ x, 0 ≤ siteAvg F x) ∧ (∑ x, siteAvg F x) ≤ 4^r * avg (d := d) ψ p := by
    constructor
    · intro x
      refine mul_nonneg h4 ?_
      refine Finset.sum_nonneg fun X _ => ?_
      by_cases hX : ψ X = 0
      · simp [hX]
      exact mul_nonneg (sq_nonneg _) (hF X (hx X hX) x)
    · unfold siteAvg
      rw [← Finset.mul_sum,← avg_sites]
      refine mul_le_mul_of_nonneg_left ?_ h4
      exact avg_mono_on fun X hX => hp X (hx X hX)
  obtain ⟨ha,ha'⟩ := hsite A f hA hf
  obtain ⟨he,he'⟩ := hsite E g hE hg
  refine ⟨siteAvg A,siteAvg E,ha,he,ha',he',?_⟩
  intro Q hQ q
  refine (avg_mono_on (d := d) (ψ := ψ) (f := rowPrice (d := d) j w Q q)
    (g := fun X => (4:ℝ)^r * ∑ x ∈ Q, (A X x + if q then 0 else E X x))
    ?_).trans_eq ?_
  · intro X hX
    have h := hx X hX
    exact rowPrice_of_covered (hA X h) (hE X h) (hc X h) Q hQ q
  rw [avg_times,avg_sites,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases q <;> simp [siteAvg,avg_plus,mul_add]

end FromZero.Record
