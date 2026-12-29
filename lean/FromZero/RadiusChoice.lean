-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RadiusMean
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open WeakExchange.Absorb Clean HubbardCoexistence.Phys
variable {ψ : Vec d L} {K γ τ α : ℝ} {M r : ℕ}

def priceTarget (d : Dim) (b α : ℝ) := unitPrice d b α / gridFactor d / 61450

lemma priceTarget_pos (d : Dim) (hb : 0 < b) (hα : 0 < α) :
    0 < priceTarget d b α := by
  have h := grid_factor_pos d
  unfold priceTarget unitPrice
  positivity

theorem choose_radius_range (d : Dim) (hb : 0 < b) (hα : 0 < α) (hk : 0 < K) :
    ∃ M : ℕ, 20 ≤ M ∧ allowance d M (priceTarget d b α) K ≤ 2 * unitPrice d b α := by
  have hv : 0 < unitPrice d b α := mul_pos hα (Real.rpow_pos_of_pos hb _)
  have hf := grid_factor_pos d
  let u : ℝ := 147456 * 2^19 * K
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨M,hM,ht⟩ := exists_radius_cutoff d
    (show 0 < unitPrice d b α / gridFactor d / u by positivity)
  refine ⟨M,hM,?_⟩
  rw [le_div_iff₀ hu,le_div_iff₀ hf] at ht
  have he := div_mul_cancel₀ (unitPrice d b α) hf.ne'
  unfold allowance outerTail priceTarget
  unfold u at ht
  linarith only [ht,he]

lemma mean_selection {ι : Type} [Fintype ι] (π : Law ι) {f g : ι → ℝ} {x y : ℝ}
    (h : ∀ r, x + g r ≤ y + f r) {a : ℝ}
    (hp : π.mean f ≤ π.mean g + a) : x ≤ y + a := by
  have he := π.mean_le (f := fun r => x + g r) (g := fun r => y + f r) (fun r _ => h r)
  rw [Law.mean_add,Law.mean_add,Law.mean_const,Law.mean_const] at he
  linarith only [he,hp]

/-- The measurable gain function depends on the state, but the
same function must work for every radius in the support of the law. -/
def atRadius (G : Layout d L) (t : G.Record) (U τ K γ x y : ℝ) :=
  ∃ g : V d L → ℝ, (∀ a, 0 ≤ g a) ∧
    (∀ a ∈ eligible G t, g a ≤ 2 * G.scale U 0 ^ d.toNat) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M →
      x + γ * ∑ a ∈ earns G t r, g a ≤ y + chargePrice G t r U τ K g

theorem absorb_radius (hu : 0 < U) (hM : 20 ≤ G.M) (hn : ‖ψ‖ = 1)
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (ht : 0 ≤ τ) (hz : 147456*K ≤ γ * G.scale U 0)
    (hprice : allowance d G.M τ K ≤ 2 * unitPrice d b α)
    {x y : ℝ} (hr : atRadius G t U τ K γ x y) :
    x ≤ y + 2 * unitPrice d b α * area G U t ψ := by
  obtain ⟨g,hg,hcap,hr⟩ := hr
  refine mean_selection (radiusLaw G.M hM) ?_
    (average_price G t hu hM hn hk hc ht hz hprice g hg hcap)
  intro r
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_Icc.mp r.2
  exact hr _ hr₁ (by omega)

end FromZero.Leaf
