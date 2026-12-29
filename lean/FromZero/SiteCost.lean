-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalRemoval
public import FromZero.DefectNorm
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L h r : ℕ} [NeZero L] {s : Seeds (V d L)}
    {ψ : Vec d L} {κ K : ℝ}

def mainError (s : Seeds (V d L)) (κ : ℝ) (X : Occupation d L) :=
  let Y := defects (d := d) X
  stopped (law (d := d) s) Y + κ^2 * count (law (d := d) s) Y s.single

def tailError (s : Seeds (V d L)) (X : Occupation d L) :=
  let Y := defects (d := d) X
  stopped (law (d := d) s) Y + (∑ x, s.base x) +
    count (law (d := d) s) Y (fun x => s.single x + s.base x)

def siteBound (s : Seeds (V d L)) (κ K : ℝ) (r : ℕ) (X : Occupation d L) :=
  ∃ f g : V d L → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
    (∑ x, f x) ≤ K * mainError (d := d) s κ X ∧
    (∑ x, g x) ≤ K * tailError (d := d) s X ∧
    ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
      rowLoss (d := d) s Q q X + 2 * hitCost (d := d) s Q X ≤
        ∑ x ∈ Q, (f x + if q then 0 else g x)

def SiteLaw (d : Dim) :=
  ∀ r : ℕ, 3 ≤ r → ∀ C₁ : ℝ, 0 < C₁ → ∃ K : ℝ, 0 < K ∧
    ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L → ∀ s : Seeds (V d L), ∀ κ : ℝ,
      s.good d.toNat r (distance (d := d)) C₁ κ →
      ∀ X, allowed (defects (d := d) X) → siteBound (d := d) s κ K r X

lemma avg_mono_on {f g : Occupation d L → ℝ}
    (hf : ∀ X, ψ X ≠ 0 → f X ≤ g X) :
    avg (d := d) ψ f ≤ avg (d := d) ψ g := by
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hx : ψ X = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (hf X hx) (sq_nonneg _)

lemma avg_times (ψ : Vec d L) (a : ℝ) (f : Occupation d L → ℝ) :
    avg (d := d) ψ (fun X => a * f X) = a * avg (d := d) ψ f := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_plus (ψ : Vec d L) (f g : Occupation d L → ℝ) :
    avg (d := d) ψ (fun X => f X + g X) = avg (d := d) ψ f + avg (d := d) ψ g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

lemma avg_sites (ψ : Vec d L) (Q : SetOfSites d L) (F : Occupation d L → V d L → ℝ) :
    avg (d := d) ψ (fun X => ∑ x ∈ Q, F X x) =
      ∑ x ∈ Q, avg (d := d) ψ (fun X => F X x) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem average_site_bound
    (hb : ∀ X, allowed (defects (d := d) X) → siteBound (d := d) s κ K r X)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    ∃ f g : V d L → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      (∑ x, f x) ≤ K * avg (d := d) ψ (mainError (d := d) s κ) ∧
      (∑ x, g x) ≤ K * avg (d := d) ψ (tailError (d := d) s) ∧
      ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q → ∀ q : Bool,
        avg (d := d) ψ (fun X => rowLoss (d := d) s Q q X + 2 * hitCost (d := d) s Q X) ≤
          ∑ x ∈ Q, (f x + if q then 0 else g x) := by
  have hx (X : Occupation d L) (hn : ψ X ≠ 0) : allowed (defects (d := d) X) :=
    (charge_allowed hh (by_contra fun h => hn (hψ X h))).1
  unfold siteBound at hb
  choose! F G hF hG h₁ h₂ h₃ using hb
  let f := fun x => avg (d := d) ψ (fun X => F X x)
  let g := fun x => avg (d := d) ψ (fun X => G X x)
  refine ⟨f,g,?_,?_,?_,?_,?_⟩
  · intro x
    refine Finset.sum_nonneg fun X _ => ?_
    by_cases h : ψ X = 0
    · simp [h]
    exact mul_nonneg (sq_nonneg _) (hF X (hx X h) x)
  · intro x
    refine Finset.sum_nonneg fun X _ => ?_
    by_cases h : ψ X = 0
    · simp [h]
    exact mul_nonneg (sq_nonneg _) (hG X (hx X h) x)
  · unfold f
    rw [← avg_sites,← avg_times]
    exact avg_mono_on fun X h => h₁ X (hx X h)
  · unfold g
    rw [← avg_sites,← avg_times]
    exact avg_mono_on fun X h => h₂ X (hx X h)
  intro Q hQ q
  refine (avg_mono_on (d := d) (ψ := ψ) (g := fun X =>
    ∑ x ∈ Q, (F X x + if q then 0 else G X x))
    (fun X h => h₃ X (hx X h) Q hQ q)).trans_eq ?_
  rw [avg_sites]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases q
  · exact avg_plus ψ (fun X => F X x) (fun X => G X x)
  simp [f]

end FromZero.Clean
