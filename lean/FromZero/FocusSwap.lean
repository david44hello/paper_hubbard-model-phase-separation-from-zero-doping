-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FreshGrowth
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {Y B : Config A} {π ρ : Pairs A}

def focus (B : Config A) (π ρ : Pairs A) := outerSwap B ρ π

theorem focus_law (W : Weights A) (t : Bool) (hb : B ⊆ Y)
    (hπ : Valid Y π) (hρ : Valid Y ρ) :
    let p := focus B π ρ
    let q := focus B ρ π
    Valid Y p ∧ Valid Y q ∧
    focus B p q = π ∧ focus B q p = ρ ∧
    weight W Y t p * weight W Y t q = weight W Y t π * weight W Y t ρ ∧
    (∀ u ∈ B, ∀ v, incident p u v ↔ incident ρ u v) ∧
    (∀ u ∉ grow B ∅ π ρ, ∀ v, incident p u v ↔ incident π u v) := by
  obtain ⟨hp,hq,_,h₁,h₂,hw,hi,_⟩ := outerSwap_law hb hρ hπ W t
  refine ⟨hp,hq,h₂,h₁,hw.trans (mul_comm _ _),hi,?_⟩
  intro u hu v
  have hc (p : A × A) (h : p ∈ π ∨ p ∈ ρ) :
      (false,p.1) ∈ grow B ∅ π ρ ↔ (true,p.2) ∈ grow B ∅ π ρ := by
    apply cluster_grow_closed
    exact h.imp (fun he => Or.inl ⟨rfl,rfl,he⟩) (fun he => Or.inl ⟨rfl,rfl,he⟩)
  unfold focus outerSwap
  rw [cluster_grow_swap B ∅ ρ π]
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  cases i <;> cases j <;> simp [incident,hu]
  have h₁ (h : (y,x) ∈ π ∨ (y,x) ∈ ρ) : (false,y) ∉ grow B ∅ π ρ :=
    fun h' => hu ((hc _ h).mp h')
  by_cases h : (y,x) ∈ π ∨ (y,x) ∈ ρ
  · simp [h₁ h]
  simp only [not_or] at h
  simp [h.1,h.2]

lemma focus_disjoint (W : Weights A) (t : Bool) (hb : B ⊆ Y)
    (hπ : Valid Y π) (hρ : Valid Y ρ) (T : Config A)
    (hd : Disjoint (grow B ∅ π ρ) T) :
    ∀ u ∈ T, ∀ v, incident π u v ↔ incident (focus B π ρ) u v :=
  fun u hu v => ((focus_law W t hb hπ hρ).2.2.2.2.2.2 u (Finset.disjoint_right.mp hd hu) v).symm

/-- Exchange on the components of B preserves the product matching law. -/
theorem focus_mean (W : Weights A) (t : Bool) (hb : B ⊆ Y)
    (f : Pairs A → Pairs A → ℝ) :
    mean W Y t (fun π => mean W Y t (f π)) =
    mean W Y t (fun π => mean W Y t (fun ρ => f (focus B π ρ) (focus B ρ π))) := by
  let D := matchings Y ×ˢ matchings Y
  let e := fun p : Pairs A × Pairs A => (focus B p.1 p.2,focus B p.2 p.1)
  have h (p : Pairs A × Pairs A) (hp : p ∈ D) :
      e p ∈ D ∧ e (e p) = p ∧
      massAt W Y t (e p).1 * massAt W Y t (e p).2 =
        massAt W Y t p.1 * massAt W Y t p.2 := by
    obtain ⟨hπ,hρ⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hb',he,he',hw,_⟩ :=
      focus_law W t hb (Finset.mem_filter.mp hπ).2 (Finset.mem_filter.mp hρ).2
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb'⟩⟩,Prod.ext he he',?_⟩
    unfold massAt
    rw [div_mul_div_comm,div_mul_div_comm,← hw]
  simp only [mean_by_mass,Finset.mul_sum,← mul_assoc]
  rw [← Finset.sum_product',← Finset.sum_product']
  symm
  refine Finset.sum_nbij' e e (fun p h' => (h p h').1) (fun p h' => (h p h').1)
    (fun p h' => (h p h').2.1) (fun p h' => (h p h').2.1) ?_
  intro p hp
  rw [(h p hp).2.2]

end FromZero.Match
