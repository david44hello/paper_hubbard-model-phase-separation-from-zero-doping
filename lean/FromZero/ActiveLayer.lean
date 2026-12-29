-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HotGain
public import FromZero.UnionSurface
public import FromZero.FilledLaw
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf ExactHubbard.Coherent WeakExchange.Absorb
variable {n k : ℕ} {R : Recorded d L n} {gauge : TJConf (V d L) → ℝ}
    {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c τ : ℝ}
    {a : V d L} {C₂ m δ : ℝ}

variable {z : V d L}

def activeKind (G : Layout d L) (A : Region d L) (z : V d L) : Kind :=
  if enlarged d L G.q z ⊆ A then .void else .unread

lemma active_cover (G : Layout d L) (A : Region d L) :
    Aᶜ ⊆ Outside.nonVoidZone d L G.q (activeKind G A) := by
  intro x hx
  have hz : foot G x ∈ corners d L G.q := Whitney.cornerOf_mem_corners _
  have he : x ∈ enlarged d L G.q (foot G x) := Outside.cube_subset_enlarged hz (foot_mem G x)
  refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨hz,?_⟩,he⟩
  have hn : ¬ enlarged d L G.q (foot G x) ⊆ A := fun hs => Finset.mem_compl.mp hx (hs he)
  rw [activeKind,ite_eq_right hn]
  decide

lemma at_enlargement (hx : x ∈ enlarged d L G.q z) :
    torusMaxDist (foot G x) z ≤ G.q ∧ torusMaxDist x z ≤ 2*G.q := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hc,hd⟩ := Finset.mem_filter.mp ha
  have h := Whitney.torusMaxDist_lt_of_mem_cube G.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) hx (Whitney.self_mem_cube G.grid.positive a)
  rw [foot,← Whitney.eq_cornerOf_of_mem_cube G.grid.divides hc hx]
  exact ⟨hd,(Whitney.torusMaxDist_triangle _ a _).trans (by omega)⟩

lemma active_near {π : Law (Region d L)} (hr : 10 ≤ r) (hm : r+10 ≤ G.M)
    (hi : ∀ I, 0 < π.weight I → NearDense G t r I) (u : Draw d G.q) :
    Outside.extNonVoidCubes d L G.q π (activeKind G (voidSide G t u)) ⊆ nearCubes G t := by
  intro z hz
  obtain ⟨hz,I,hI,he⟩ := Finset.mem_filter.mp hz
  have hn : ¬ enlarged d L G.q z ⊆ voidSide G t u := fun h =>
    (Finset.mem_filter.mp hz).2 (ite_eq_left h)
  obtain ⟨x,hx⟩ := he
  obtain ⟨hx,hxi⟩ := Finset.mem_inter.mp hx
  obtain ⟨y,hy,hya⟩ := Finset.not_subset.mp hn
  have hgap : ∃ a ∈ enlarged d L G.q z, a ∈ (I ∪ voidSide G t u)ᶜ := by
    by_cases hxa : x ∈ voidSide G t u
    · have hny : y ∉ I := by
        intro hyi
        have hd := dense_separation (hi I hI) hr hyi hxa
        have h₁ := (at_enlargement hx).2
        have h₂ := (at_enlargement hy).2
        rw [Whitney.torusMaxDist_comm] at h₁
        have h₃ := Whitney.torusMaxDist_triangle y z x
        omega
      exact ⟨y,hy,by simp [hny,hya]⟩
    exact ⟨x,hx,by simp [Finset.mem_compl.mp hxi,hxa]⟩
  obtain ⟨a,ha,he⟩ := hgap
  obtain ⟨_,w,hw,hd⟩ := Finset.mem_filter.mp (layer_near (hi I hI) hr he)
  have hc : z ∈ G.centers 0 := by rw [base_corners]; exact (Finset.mem_filter.mp hz).1
  have h₁ := (at_enlargement ha).1
  rw [Whitney.torusMaxDist_comm] at h₁
  refine Finset.mem_filter.mpr ⟨hc,w,hw,(Whitney.torusMaxDist_triangle _ (foot G a) _).trans ?_⟩
  refine le_trans ?_ (Nat.mul_le_mul_right G.q (by omega : r+3 ≤ G.M+1))
  rw [add_mul] at hd ⊢
  omega

lemma active_fits (G : Layout d L) (hr : (filled A f).RecordedBy R)
    (hg : IsLocalGauge (torusGraph d.toNat L) gauge) {J : ℝ} (hb : 0 < b) :
    ∀ η, family R gauge η ≠ 0 →
      ∀ z ∈ corners d L G.q, G.grid.fits J b (activeKind G A z) z (holes η) := by
  intro η hη z hz
  by_cases h : enlarged d L G.q z ⊆ A
  · have hzero : blockCount (G.grid.χ z) (holes η) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hh : G.grid.χ z x = 0 := by
        by_contra hh
        obtain ⟨y,hy,hxy⟩ := G.grid.support z hz x hh
        have hd : torusMaxDist (foot G x) z ≤ 1*G.q :=
          torusMaxDist_corners_le_of_mem_cube G.grid.positive G.grid.divides
            (Whitney.cornerOf_mem_corners _) hz (foot_mem G x) hy (by omega)
        have hxA := h (Finset.mem_biUnion.mpr ⟨foot G x,
          Finset.mem_filter.mpr ⟨Whitney.cornerOf_mem_corners _,by simpa using hd⟩,foot_mem G x⟩)
        apply hη
        ext i
        change R.waves gauge i η = 0
        by_contra hi
        have he := no_inside_holes hr hg hi
        exact (Finset.mem_sdiff.mp (show x ∈ holes η \ A by rw [he]; exact hx)).2 hxA
      rw [hh]; norm_num
    rw [activeKind,ite_eq_left h]
    simp only [WeakExchange.Grid.fits,WeakExchange.Grid.occ,hzero,zero_div]
    constructor <;> positivity
  rw [activeKind,ite_eq_right h]
  trivial

end FromZero.Patch
