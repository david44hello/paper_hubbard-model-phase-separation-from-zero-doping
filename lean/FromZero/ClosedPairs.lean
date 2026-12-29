-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ClusterSwap
public import FromZero.FiberMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X T : Config A} {π τ : Pairs A}

def ClosedOn (T : Config A) (π : Pairs A) :=
  ∀ p ∈ π, (false,p.1) ∈ T ↔ (true,p.2) ∈ T

def innerPart (T : Config A) (π : Pairs A) := π.filter fun p => (false,p.1) ∈ T
def outerPart (T : Config A) (π : Pairs A) := π.filter fun p => (false,p.1) ∉ T

omit [Fintype A] in
lemma parts_union (T : Config A) (π : Pairs A) :
    innerPart T π ∪ outerPart T π = π := cluster_split T π

lemma valid_inner (hπ : Valid X π) (hc : ClosedOn T π) :
    Valid (X ∩ T) (innerPart T π) := by
  have hv : ∀ p ∈ π, (false,p.1) ∈ X ∩ T ↔ (true,p.2) ∈ X ∩ T := by
    intro p hp
    obtain ⟨hx,hy⟩ := cluster_pair_ends hπ hp
    simp only [Finset.mem_inter,hx,hy,true_and,hc p hp]
  have he : (π.filter fun p => (false,p.1) ∈ X ∩ T) = innerPart T π := by
    ext p
    by_cases hp : p ∈ π
    · simp [innerPart,hp,(cluster_pair_ends hπ hp).1]
    simp [innerPart,hp]
  rw [← he]
  exact valid_restrict_holes hπ Finset.inter_subset_left hv

lemma valid_outer (hπ : Valid X π) (hc : ClosedOn T π) :
    Valid (X \ T) (outerPart T π) := cluster_valid_outside hπ hc

lemma valid_combine (hi : Valid (X ∩ T) π) (ho : Valid (X \ T) τ) :
    Valid X (π ∪ τ) ∧ innerPart T (π ∪ τ) = π ∧ outerPart T (π ∪ τ) = τ := by
  have he : X \ (X ∩ T) = X \ T := by ext u; simp
  have h₁ (p : A × A) (hp : p ∈ π) := (Finset.mem_inter.mp (cluster_pair_ends hi hp).1).2
  have h₂ (p : A × A) (hp : p ∈ τ) := (Finset.mem_sdiff.mp (cluster_pair_ends ho hp).1).2
  refine ⟨valid_seed_union Finset.inter_subset_left hi (he.symm ▸ ho),?_,?_⟩
  · ext p
    by_cases hp : p ∈ π
    · simp [innerPart,hp,h₁ p hp]
    by_cases ht : p ∈ τ
    · simp [innerPart,hp,ht,h₂ p ht]
    simp [innerPart,hp,ht]
  ext p
  by_cases ht : p ∈ τ
  · simp [outerPart,ht,h₂ p ht]
  by_cases hp : p ∈ π
  · simp [outerPart,hp,ht,h₁ p hp]
  simp [outerPart,hp,ht]

lemma weight_combine (W : Weights A) (t : Bool)
    (hi : Valid (X ∩ T) π) (ho : Valid (X \ T) τ) :
    weight W X t (π ∪ τ) = weight W (X ∩ T) t π * weight W (X \ T) t τ := by
  have he : X \ (X ∩ T) = X \ T := by ext u; simp
  have hv : Valid (X \ (X ∩ T)) τ := he.symm ▸ ho
  rw [weight_matching_extension W Finset.inter_subset_left hi hv t,he]

lemma weight_resample (W : Weights A) (t : Bool)
    (hπ : Valid X π) (hc : ClosedOn T π) (ho : Valid (X \ T) τ) :
    weight W X t (innerPart T π ∪ τ) * weight W (X \ T) t (outerPart T π) =
      weight W X t π * weight W (X \ T) t τ := by
  have hi := valid_inner hπ hc
  have hp := weight_combine W t hi (valid_outer hπ hc)
  rw [parts_union] at hp
  rw [weight_combine W t hi ho,hp]
  ring

lemma incident_combine (_hπ : Valid X π) (hc : ClosedOn T π)
    (ho : Valid (X \ T) τ) {u : Defect A} (hu : u ∈ T) (v : Defect A) :
    incident π u v ↔ incident (innerPart T π ∪ τ) u v := by
  have ht : ¬incident τ u v := fun h =>
    (Finset.mem_sdiff.mp (incident_mem_right ho (Or.symm h))).2 hu
  have hi : incident π u v ↔ incident (innerPart T π) u v := by
    rcases u with ⟨i,x⟩
    rcases v with ⟨j,y⟩
    cases i <;> cases j <;> simp [incident,innerPart,hu]
    exact fun h => (hc _ h).mpr hu
  rw [hi]
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  cases i <;> cases j <;> simp [incident] at ht ⊢
  · simp [ht]
  · simp [ht]

end FromZero.Match
