-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiberSum
public import FromZero.WeightedVariation
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

def outerSwap (B : Config A) (π τ : Pairs A) : Pairs A :=
  (π.filter fun p => (false,p.1) ∈ grow B ∅ π τ) ∪
    (τ.filter fun p => (false,p.1) ∉ grow B ∅ π τ)

lemma cluster_grow_swap (B V₀ : Config A) (π τ : Pairs A) :
    grow B V₀ π τ = grow B V₀ τ π := by
  have hc : component π τ = component τ π := by
    funext u
    exact component_swap π τ u
  unfold grow
  rw [hc]

lemma cluster_mem_grow (B : Config A) (π τ : Pairs A) (u : Defect A) :
    u ∈ grow B ∅ π τ ↔ ∃ b ∈ B, u ∈ component π τ b := by
  simp only [grow, Finset.sdiff_empty, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (hu | ⟨b, hb, hu⟩)
    · exact ⟨u, hu, self_mem_component⟩
    · exact ⟨b, hb, hu⟩
  · intro h
    exact Or.inr h

lemma cluster_grow_subset {X B : Config A} {π τ : Pairs A}
    (hB : B ⊆ X) (hπ : Valid X π) (hτ : Valid X τ) :
    grow B ∅ π τ ⊆ X := by
  intro u hu
  obtain ⟨b, hb, hub⟩ := (cluster_mem_grow B π τ u).mp hu
  exact component_subset hπ hτ (hB hb) hub

lemma cluster_grow_closed (B : Config A) {π τ : Pairs A}
    {u v : Defect A} (h : linked π τ u v) :
    u ∈ grow B ∅ π τ ↔ v ∈ grow B ∅ π τ := by
  simp only [cluster_mem_grow]
  constructor
  · rintro ⟨b, hb, hu⟩
    exact ⟨b, hb, (mem_component_iff_of_linked h).mp hu⟩
  · rintro ⟨b, hb, hv⟩
    exact ⟨b, hb, (mem_component_iff_of_linked h).mpr hv⟩

lemma cluster_pair_ends {X : Config A} {π : Pairs A}
    (hπ : Valid X π) {p : A × A} (hp : p ∈ π) :
    (false,p.1) ∈ X ∧ (true,p.2) ∈ X := by
  have hh : p.1 ∈ holes X :=
    hπ.2.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hd : p.2 ∈ doubles X := by
    rw [← hπ.1]
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  exact ⟨by simpa [holes] using hh, by simpa [doubles] using hd⟩

private lemma cluster_closed_complement {X S : Config A} {π : Pairs A}
    (hπ : Valid X π)
    (hc : ∀ p ∈ π, (false,p.1) ∈ S ↔ (true,p.2) ∈ S) :
    ∀ p ∈ π, (false,p.1) ∈ X \ S ↔ (true,p.2) ∈ X \ S := by
  intro p hp
  obtain ⟨hh, hd⟩ := cluster_pair_ends hπ hp
  simp only [Finset.mem_sdiff, hh, hd, true_and]
  exact not_congr (hc p hp)

lemma cluster_valid_outside {X S : Config A} {π : Pairs A}
    (hπ : Valid X π)
    (hc : ∀ p ∈ π, (false,p.1) ∈ S ↔ (true,p.2) ∈ S) :
    Valid (X \ S) (π.filter fun p => (false,p.1) ∉ S) := by
  have hs : X \ S ⊆ X := by
    intro u hu
    exact (Finset.mem_sdiff.mp hu).1
  have hv := valid_restrict_holes hπ hs (cluster_closed_complement hπ hc)
  have he :
      (π.filter fun p => (false,p.1) ∈ X \ S) =
        (π.filter fun p => (false,p.1) ∉ S) := by
    ext p
    by_cases hp : p ∈ π
    · have hh := (cluster_pair_ends hπ hp).1
      simp [hp, hh]
    · simp [hp]
  rw [he] at hv
  exact hv

private def clusterExchange (S : Config A) (π τ : Pairs A) : Pairs A :=
  (π.filter fun p => (false,p.1) ∈ S) ∪
    (τ.filter fun p => (false,p.1) ∉ S)

omit [Fintype A] in
lemma cluster_split (S : Config A) (π : Pairs A) :
    (π.filter fun p => (false,p.1) ∈ S) ∪
      (π.filter fun p => (false,p.1) ∉ S) = π := by
  ext p
  by_cases hp : (false,p.1) ∈ S <;> simp [hp]

private lemma cluster_valid_exchange {X S : Config A} {π τ : Pairs A}
    (hS : S ⊆ X) (hπ : Valid X π) (hτ : Valid X τ)
    (hcπ : ∀ p ∈ π, (false,p.1) ∈ S ↔ (true,p.2) ∈ S)
    (hcτ : ∀ p ∈ τ, (false,p.1) ∈ S ↔ (true,p.2) ∈ S) :
    Valid X (clusterExchange S π τ) := by
  unfold clusterExchange
  exact valid_seed_union hS
    (valid_restrict_holes hπ hS hcπ)
    (cluster_valid_outside hτ hcτ)

private lemma cluster_weight_exchange {X S : Config A} {π τ : Pairs A}
    (hS : S ⊆ X) (hπ : Valid X π) (hτ : Valid X τ)
    (hcπ : ∀ p ∈ π, (false,p.1) ∈ S ↔ (true,p.2) ∈ S)
    (hcτ : ∀ p ∈ τ, (false,p.1) ∈ S ↔ (true,p.2) ∈ S)
    (W : Weights A) (t : Bool) :
    weight W X t (clusterExchange S π τ) *
        weight W X t (clusterExchange S τ π) =
      weight W X t π * weight W X t τ := by
  have hiπ : Valid S (π.filter fun p => (false,p.1) ∈ S) :=
    valid_restrict_holes hπ hS hcπ
  have hiτ : Valid S (τ.filter fun p => (false,p.1) ∈ S) :=
    valid_restrict_holes hτ hS hcτ
  have hoπ : Valid (X \ S) (π.filter fun p => (false,p.1) ∉ S) :=
    cluster_valid_outside hπ hcπ
  have hoτ : Valid (X \ S) (τ.filter fun p => (false,p.1) ∉ S) :=
    cluster_valid_outside hτ hcτ
  have hwp := weight_matching_extension W hS hiπ hoπ t
  have hwt := weight_matching_extension W hS hiτ hoτ t
  rw [cluster_split S π] at hwp
  rw [cluster_split S τ] at hwt
  unfold clusterExchange
  rw [weight_matching_extension W hS hiπ hoτ t,
    weight_matching_extension W hS hiτ hoπ t, hwp, hwt]
  ring

omit [Fintype A] in
private lemma cluster_exchange_union (S : Config A) (π τ : Pairs A) :
    clusterExchange S π τ ∪ clusterExchange S τ π = π ∪ τ := by
  ext p
  by_cases hp : (false,p.1) ∈ S <;>
    simp [clusterExchange, hp, or_comm]

omit [Fintype A] in
private lemma cluster_exchange_involutive (S : Config A) (π τ : Pairs A) :
    clusterExchange S (clusterExchange S π τ) (clusterExchange S τ π) = π := by
  ext p
  by_cases hp : (false,p.1) ∈ S <;> simp [clusterExchange, hp]

omit [Fintype A] in
private lemma cluster_linked_exchange (S : Config A) (π τ : Pairs A)
    (u v : Defect A) :
    linked (clusterExchange S π τ) (clusterExchange S τ π) u v ↔
      linked π τ u v := by
  have hm (p : A × A) :
      (p ∈ clusterExchange S π τ ∨ p ∈ clusterExchange S τ π) ↔
        (p ∈ π ∨ p ∈ τ) := by
    simpa only [Finset.mem_union] using
      (show p ∈ clusterExchange S π τ ∪ clusterExchange S τ π ↔ p ∈ π ∪ τ by
        rw [cluster_exchange_union S π τ])
  rcases u with ⟨b, x⟩
  rcases v with ⟨c, y⟩
  cases b <;> cases c
  · simp [linked, incident]
  · simpa [linked, incident] using hm (x,y)
  · simpa [linked, incident] using hm (y,x)
  · simp [linked, incident]

private lemma cluster_grow_exchange (S B V₀ : Config A) (π τ : Pairs A) :
    grow B V₀ (clusterExchange S π τ) (clusterExchange S τ π) =
      grow B V₀ π τ := by
  have hl :
      linked (clusterExchange S π τ) (clusterExchange S τ π) = linked π τ := by
    funext u v
    exact propext (cluster_linked_exchange S π τ u v)
  have hc :
      component (clusterExchange S π τ) (clusterExchange S τ π) =
        component π τ := by
    funext u
    unfold component
    rw [hl]
  unfold grow
  rw [hc]

omit [Fintype A] in
private lemma cluster_exchange_at_double {S : Config A} {π τ : Pairs A}
    (hcπ : ∀ p ∈ π, (false,p.1) ∈ S ↔ (true,p.2) ∈ S)
    (hcτ : ∀ p ∈ τ, (false,p.1) ∈ S ↔ (true,p.2) ∈ S)
    {p : A × A} (hpS : (true,p.2) ∈ S) :
    p ∈ clusterExchange S π τ ↔ p ∈ π := by
  simp only [clusterExchange, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, hn⟩)
    · exact hp
    · exact False.elim (hn ((hcτ p hp).mpr hpS))
  · intro hp
    exact Or.inl ⟨hp, (hcπ p hp).mpr hpS⟩

omit [Fintype A] in
private lemma cluster_incident_exchange {S : Config A} {π τ : Pairs A}
    (hcπ : ∀ p ∈ π, (false,p.1) ∈ S ↔ (true,p.2) ∈ S)
    (hcτ : ∀ p ∈ τ, (false,p.1) ∈ S ↔ (true,p.2) ∈ S)
    {u v : Defect A} (hu : u ∈ S) :
    incident (clusterExchange S π τ) u v ↔ incident π u v := by
  rcases u with ⟨b, x⟩
  rcases v with ⟨c, y⟩
  cases b <;> cases c
  · simp [incident]
  · simp [incident, clusterExchange, hu]
  · simpa [incident] using
      (cluster_exchange_at_double hcπ hcτ (p := (y,x)) hu)
  · simp [incident]

omit [Fintype A] in
private lemma cluster_exchange_fst_mem (S : Config A) (π τ : Pairs A) (x : A) :
    x ∈ (clusterExchange S π τ).image Prod.fst ↔
      if (false,x) ∈ S then x ∈ π.image Prod.fst else x ∈ τ.image Prod.fst := by
  by_cases hx : (false,x) ∈ S
  · rw [ite_eq_left hx]
    constructor
    · intro h
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp h
      have hpS : (false,p.1) ∈ S := by simpa only [hpx] using hx
      exact Finset.mem_image.mpr
        ⟨p, by simpa [clusterExchange, hpS] using hp, hpx⟩
    · intro h
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp h
      have hpS : (false,p.1) ∈ S := by simpa only [hpx] using hx
      exact Finset.mem_image.mpr
        ⟨p, by simp [clusterExchange, hpS, hp], hpx⟩
  · rw [ite_eq_right hx]
    constructor
    · intro h
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp h
      have hpS : (false,p.1) ∉ S := by simpa only [hpx] using hx
      exact Finset.mem_image.mpr
        ⟨p, by simpa [clusterExchange, hpS] using hp, hpx⟩
    · intro h
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp h
      have hpS : (false,p.1) ∉ S := by simpa only [hpx] using hx
      exact Finset.mem_image.mpr
        ⟨p, by simp [clusterExchange, hpS, hp], hpx⟩

private lemma cluster_marks_exchange (X S : Config A) (π τ : Pairs A) (x : A) :
    x ∈ marks X (clusterExchange S π τ) ↔
      if (false,x) ∈ S then x ∈ marks X π else x ∈ marks X τ := by
  by_cases hx : (false,x) ∈ S
  · simp only [marks, Finset.mem_sdiff, cluster_exchange_fst_mem, ite_eq_left hx]
  · simp only [marks, Finset.mem_sdiff, cluster_exchange_fst_mem, ite_eq_right hx]

theorem outerSwap_law {X B : Config A} {π τ : Pairs A}
    (hB : B ⊆ X) (hπ : Valid X π) (hτ : Valid X τ) (W : Weights A) (t : Bool) :
    let σ := outerSwap B π τ
    let ρ := outerSwap B τ π
    Valid X σ ∧ Valid X ρ ∧
      grow B ∅ σ ρ = grow B ∅ π τ ∧
      outerSwap B σ ρ = π ∧ outerSwap B ρ σ = τ ∧
      weight W X t σ * weight W X t ρ = weight W X t π * weight W X t τ ∧
      (∀ u ∈ B, ∀ v, incident σ u v ↔ incident π u v) ∧
      (∀ x, x ∈ marks X σ ↔ if (false,x) ∈ grow B ∅ π τ then
        x ∈ marks X π else x ∈ marks X τ) := by
  let S : Config A := grow B ∅ π τ
  have hrev : grow B ∅ τ π = S :=
    cluster_grow_swap B ∅ τ π
  have hσ : outerSwap B π τ = clusterExchange S π τ := rfl
  have hρ : outerSwap B τ π = clusterExchange S τ π := by
    simp only [outerSwap, hrev, clusterExchange]
  have hS : S ⊆ X := cluster_grow_subset hB hπ hτ
  have hBS : B ⊆ S := by
    intro u hu
    exact (cluster_mem_grow B π τ u).mpr ⟨u, hu, self_mem_component⟩
  have hcπ : ∀ p ∈ π, (false,p.1) ∈ S ↔ (true,p.2) ∈ S := by
    intro p hp
    exact cluster_grow_closed B
      (show linked π τ (false,p.1) (true,p.2) from
        Or.inl (Or.inl ⟨rfl, rfl, hp⟩))
  have hcτ : ∀ p ∈ τ, (false,p.1) ∈ S ↔ (true,p.2) ∈ S := by
    intro p hp
    exact cluster_grow_closed B
      (show linked π τ (false,p.1) (true,p.2) from
        Or.inr (Or.inl ⟨rfl, rfl, hp⟩))
  have hvσ : Valid X (clusterExchange S π τ) :=
    cluster_valid_exchange hS hπ hτ hcπ hcτ
  have hvρ : Valid X (clusterExchange S τ π) :=
    cluster_valid_exchange hS hτ hπ hcτ hcπ
  have hG :
      grow B ∅ (clusterExchange S π τ) (clusterExchange S τ π) = S :=
    cluster_grow_exchange S B ∅ π τ
  have hGrev :
      grow B ∅ (clusterExchange S τ π) (clusterExchange S π τ) = S :=
    (cluster_grow_exchange S B ∅ τ π).trans hrev
  dsimp only
  simp only [hσ, hρ]
  refine ⟨hvσ, hvρ, hG, ?_, ?_, ?_, ?_, ?_⟩
  · change clusterExchange
        (grow B ∅ (clusterExchange S π τ) (clusterExchange S τ π))
        (clusterExchange S π τ) (clusterExchange S τ π) = π
    rw [hG]
    exact cluster_exchange_involutive S π τ
  · change clusterExchange
        (grow B ∅ (clusterExchange S τ π) (clusterExchange S π τ))
        (clusterExchange S τ π) (clusterExchange S π τ) = τ
    rw [hGrev]
    exact cluster_exchange_involutive S τ π
  · exact cluster_weight_exchange hS hπ hτ hcπ hcτ W t
  · intro u hu v
    exact cluster_incident_exchange hcπ hcτ (hBS hu)
  · intro x
    exact cluster_marks_exchange X S π τ x

end FromZero.Match
