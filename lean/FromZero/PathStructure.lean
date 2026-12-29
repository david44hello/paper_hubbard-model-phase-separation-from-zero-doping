-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Cleaning
public import FromZero.Partition
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match
variable {A : Type}

/-- Orient the τ edges from holes to doublons and the π edges from
doublons to holes. A π-mark is a source for this orientation. -/
def alternatingStep (π τ : Pairs A) (u v : Defect A) : Prop :=
  (u.1 = false ∧ v.1 = true ∧ (u.2,v.2) ∈ τ) ∨
  (v.1 = false ∧ u.1 = true ∧ (v.2,u.2) ∈ π)

variable {π τ : Pairs A} {u v w : Defect A}

lemma linked_symm (h : linked π τ u v) : linked π τ v u := by
  rcases h with (hp|hp)|(ht|ht)
  · exact .inl (.inr hp)
  · exact .inl (.inl hp)
  · exact .inr (.inr ht)
  · exact .inr (.inl ht)

lemma linked_alternating (h : linked π τ u v) :
    alternatingStep π τ u v ∨ alternatingStep π τ v u := by
  rcases h with (hp|hp)|(ht|ht)
  · exact .inr (.inr hp)
  · exact .inl (.inr hp)
  · exact .inl (.inl ht)
  · exact .inr (.inl ht)

lemma reverse_linked_path (h : Relation.ReflTransGen (linked π τ) u v) :
    Relation.ReflTransGen (linked π τ) v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    exact (Relation.ReflTransGen.single (linked_symm he)).trans ih

variable [Fintype A]
variable {X B : Config A} {x y : A}

lemma mem_component_iff :
    v ∈ component π τ u ↔ Relation.ReflTransGen (linked π τ) u v := by
  simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]

lemma self_mem_component : u ∈ component π τ u :=
  mem_component_iff.mpr .refl

lemma component_eq_of_mem (hv : v ∈ component π τ u) :
    component π τ v = component π τ u := by
  have hp := mem_component_iff.mp hv
  ext z
  rw [mem_component_iff, mem_component_iff]
  exact ⟨fun h => hp.trans h, fun h => (reverse_linked_path hp).trans h⟩

lemma mem_component_iff_of_linked (h : linked π τ v w) :
    v ∈ component π τ u ↔ w ∈ component π τ u := by
  rw [mem_component_iff, mem_component_iff]
  exact ⟨fun hp => .tail hp h, fun hp => .tail hp (linked_symm h)⟩

variable [DecidableEq A]

lemma incident_mem_right (hπ : Valid X π) (h : incident π u v) : v ∈ X := by
  rcases v with ⟨b,z⟩
  rcases h with ⟨_,hb,hp⟩|⟨hb,_,hp⟩
  · change b = true at hb
    subst b
    have hz : z ∈ doubles X := by
      rw [← hπ.1]
      exact Finset.mem_image.mpr ⟨(u.2,z),hp,rfl⟩
    exact (Finset.mem_filter.mp hz).2
  · change b = false at hb
    subst b
    have hz : z ∈ holes X :=
      hπ.2.1 (Finset.mem_image.mpr ⟨(z,u.2),hp,rfl⟩)
    exact (Finset.mem_filter.mp hz).2

lemma component_subset (hπ : Valid X π) (hτ : Valid X τ) (hu : u ∈ X) :
    component π τ u ⊆ X := by
  intro v hv
  rcases (mem_component_iff.mp hv).cases_tail with he|⟨w,_,hw⟩
  · subst v
    exact hu
  · rcases hw with h|h
    · exact incident_mem_right hπ h
    · exact incident_mem_right hτ h

/-! ## Alternating paths from a mark -/

lemma not_incident_of_mark (hx : x ∈ marks X π) :
    ¬ incident π (false,x) v := by
  rintro (⟨_,_,hp⟩|⟨_,he,_⟩)
  · exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_image.mpr ⟨(x,v.2),hp,rfl⟩)
  · exact Bool.false_ne_true he

lemma no_alternating_into_mark (hx : x ∈ marks X π) :
    ¬ alternatingStep π τ u (false,x) := by
  rintro (⟨_,he,_⟩|hp)
  · exact Bool.false_ne_true he
  · exact not_incident_of_mark (v := u) hx (.inl hp)

/-- The incoming edge at a doublon is determined by τ, and the
incoming edge at a hole is determined by π. -/
lemma alternating_predecessor_unique (hπ : Valid X π) (hτ : Valid X τ)
    (hu : alternatingStep π τ u w) (hv : alternatingStep π τ v w) :
    u = v := by
  rcases hu with ⟨ha,hc,hp⟩|⟨hc,ha,hp⟩
  · rcases hv with ⟨hb,_,hq⟩|⟨hc',_,_⟩
    · have he : (u.2,w.2) = (v.2,w.2) := hτ.2.2.1 hp hq rfl
      exact Prod.ext (ha.trans hb.symm) (congrArg Prod.fst he)
    · exact (Bool.false_ne_true (hc'.symm.trans hc)).elim
  · rcases hv with ⟨_,hc',_⟩|⟨_,hb,hq⟩
    · exact (Bool.false_ne_true (hc.symm.trans hc')).elim
    · have he : (w.2,u.2) = (w.2,v.2) := hπ.2.2.2 hp hq rfl
      exact Prod.ext (ha.trans hb.symm) (Prod.mk.inj he).2

/-- Every vertex reachable from a π-mark is reachable by a directed
alternating path. A backward step retraces the last directed edge,
by uniqueness of the predecessor. At the initial mark such a step
is impossible. -/
lemma alternating_path_of_mark (hπ : Valid X π) (hτ : Valid X τ)
    (hx : x ∈ marks X π)
    (h : Relation.ReflTransGen (linked π τ) (false,x) v) :
    Relation.ReflTransGen (alternatingStep π τ) (false,x) v := by
  have back {a b : Defect A}
      (hp : Relation.ReflTransGen (alternatingStep π τ) (false,x) a)
      (hb : alternatingStep π τ b a) :
      Relation.ReflTransGen (alternatingStep π τ) (false,x) b := by
    rcases hp.cases_tail with he|⟨c,hc,hca⟩
    · subst a
      exact (no_alternating_into_mark hx hb).elim
    · rw [alternating_predecessor_unique hπ hτ hb hca]
      exact hc
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    rcases linked_alternating he with hf|hb
    · exact .tail ih hf
    · exact back ih hb

/-- Two π-marks joined by a path coincide, since a nonempty directed
path cannot end at a π-mark. -/
lemma mark_eq_of_mem_component (hπ : Valid X π) (hτ : Valid X τ)
    (hx : x ∈ marks X π) (hy : y ∈ marks X π)
    (h : (false,y) ∈ component π τ (false,x)) : x = y := by
  have hp := alternating_path_of_mark hπ hτ hx (mem_component_iff.mp h)
  rcases hp.cases_tail with he|⟨w,_,hw⟩
  · have hxy := (Prod.mk.inj he).2
    subst y
    rfl
  · exact (no_alternating_into_mark hy hw).elim

lemma mark_component_injOn (hπ : Valid X π) (hτ : Valid X τ) :
    Set.InjOn (fun x => component π τ (false,x))
      {x : A | x ∈ marks X π} := by
  intro x hx y hy he
  change component π τ (false,x) = component π τ (false,y) at he
  refine mark_eq_of_mem_component hπ hτ hx hy ?_
  rw [he]
  exact self_mem_component

theorem component_marks_le_one (hπ : Valid X π) (hτ : Valid X τ)
    (u : Defect A) :
    (marks X π ∩ holes (component π τ u)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hm,hb⟩ := Finset.mem_inter.mp hx
  obtain ⟨hn,hc⟩ := Finset.mem_inter.mp hy
  have he := component_eq_of_mem (Finset.mem_filter.mp hb).2
  have hf := component_eq_of_mem (Finset.mem_filter.mp hc).2
  exact mark_component_injOn hπ hτ hm hn (he.trans hf.symm)

/-! ## Restriction of a matching and component charge -/

/-- Restrict a matching to a set containing both endpoints of each
of its edges whenever it contains either endpoint. -/
lemma valid_restrict_holes (hπ : Valid X π) (hs : B ⊆ X)
    (hc : ∀ p ∈ π, (false,p.1) ∈ B ↔ (true,p.2) ∈ B) :
    Valid B (π.filter fun p => (false,p.1) ∈ B) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc p hp).mp hb⟩
    · intro hy
      have hb := (Finset.mem_filter.mp hy).2
      have hy' : y ∈ π.image Prod.snd := by
        rw [hπ.1]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs hb⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy'
      exact Finset.mem_image.mpr
        ⟨p,Finset.mem_filter.mpr ⟨hp,(hc p hp).mpr hb⟩,rfl⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  · exact hπ.2.2.1.mono fun p hp => (Finset.mem_filter.mp hp).1
  · exact hπ.2.2.2.mono fun p hp => (Finset.mem_filter.mp hp).1

lemma marks_card_on_closed (hπ : Valid X π) (hs : B ⊆ X)
    (hc : ∀ p ∈ π, (false,p.1) ∈ B ↔ (true,p.2) ∈ B) :
    (marks X π ∩ holes B).card + (doubles B).card = (holes B).card := by
  let ρ := π.filter fun p => (false,p.1) ∈ B
  have he : marks B ρ = marks X π ∩ holes B := by
    ext x
    constructor
    · intro hx
      obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hx
      have hv := (Finset.mem_filter.mp hb).2
      refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,?_⟩,hb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs hv⟩
      · intro h
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        exact hn (Finset.mem_image.mpr
          ⟨p,Finset.mem_filter.mpr ⟨hp,hv⟩,rfl⟩)
    · intro hx
      obtain ⟨hm,hb⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_sdiff.mpr ⟨hb,?_⟩
      intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_sdiff.mp hm).2
        (Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,rfl⟩)
  rw [← he]
  exact marks_card (valid_restrict_holes hπ hs hc)

/-- Each matching contributes exactly one edge per doublon in the
component. Its remaining holes are precisely its marks there. -/
lemma component_marks_card (hπ : Valid X π) (hτ : Valid X τ) (hu : u ∈ X) :
    let B := component π τ u
    (marks X π ∩ holes B).card + (doubles B).card = (holes B).card ∧
    (marks X τ ∩ holes B).card + (doubles B).card = (holes B).card := by
  have hs := component_subset hπ hτ hu
  constructor
  · apply marks_card_on_closed hπ hs
    intro p hp
    apply mem_component_iff_of_linked
    exact .inl (.inl ⟨rfl,rfl,hp⟩)
  · apply marks_card_on_closed hτ hs
    intro p hp
    apply mem_component_iff_of_linked
    exact .inr (.inl ⟨rfl,rfl,hp⟩)

/-- The charge of a connected component is at most one. -/
theorem component_holes_le (hπ : Valid X π) (hτ : Valid X τ) (hu : u ∈ X) :
    (holes (component π τ u)).card ≤ (doubles (component π τ u)).card + 1 := by
  have hc := (component_marks_card hπ hτ hu).1
  have hm := component_marks_le_one hπ hτ u
  omega

theorem component_marks_le_one_right (hπ : Valid X π) (hτ : Valid X τ)
    (hu : u ∈ X) :
    (marks X τ ∩ holes (component π τ u)).card ≤ 1 := by
  have hc := (component_marks_card hπ hτ hu).2
  have hl := component_holes_le hπ hτ hu
  omega

/-! ## Open components and their endpoints -/

lemma mem_openPaths_iff_mark :
    component π τ u ∈ openPaths X π τ ↔
      0 < (marks X π ∩ holes (component π τ u)).card := by
  rw [openPaths, Finset.mem_image, Finset.card_pos]
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨x,Finset.mem_inter.mpr ⟨hx,?_⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [← he]
    exact self_mem_component
  · rintro ⟨x,hx⟩
    obtain ⟨hm,hb⟩ := Finset.mem_inter.mp hx
    exact ⟨x,hm,component_eq_of_mem (Finset.mem_filter.mp hb).2⟩

lemma component_mem_openPaths_iff (hπ : Valid X π) (hτ : Valid X τ)
    (hu : u ∈ X) :
    component π τ u ∈ openPaths X π τ ↔
      (holes (component π τ u)).card = (doubles (component π τ u)).card + 1 := by
  rw [mem_openPaths_iff_mark]
  have hc := (component_marks_card hπ hτ hu).1
  have hl := component_holes_le hπ hτ hu
  constructor <;> intro h <;> omega

/-- A hole marked by both matchings has no incident edge. -/
lemma component_of_common_mark (hx : x ∈ marks X π) (hy : x ∈ marks X τ) :
    component π τ (false,x) = {(false,x)} := by
  ext v
  rw [Finset.mem_singleton]
  constructor
  · intro hv
    rcases (mem_component_iff.mp hv).cases_head with he|⟨w,hw,_⟩
    · subst v
      rfl
    · rcases hw with h|h
      · exact (not_incident_of_mark hx h).elim
      · exact (not_incident_of_mark hy h).elim
  · rintro rfl
    exact self_mem_component

lemma component_card_eq_one_iff
    (hx : x ∈ marks X π ∩ holes (component π τ u))
    (hy : y ∈ marks X τ ∩ holes (component π τ u)) :
    (component π τ u).card = 1 ↔ x = y := by
  obtain ⟨hm,hb⟩ := Finset.mem_inter.mp hx
  obtain ⟨hn,hc⟩ := Finset.mem_inter.mp hy
  have hx' := (Finset.mem_filter.mp hb).2
  have hy' := (Finset.mem_filter.mp hc).2
  constructor
  · intro h
    have he := Finset.card_le_one.mp h.le (false,x) hx' (false,y) hy'
    exact congrArg Prod.snd he
  · rintro rfl
    rw [← component_eq_of_mem hx', component_of_common_mark hm hn,
      Finset.card_singleton]

/-- Distinct π-marks give distinct open components. -/
theorem openPaths_card (hπ : Valid X π) (hτ : Valid X τ) :
    (openPaths X π τ).card + (doubles X).card = (holes X).card := by
  rw [openPaths, Finset.card_image_of_injOn (mark_component_injOn hπ hτ)]
  exact marks_card hπ

/-- The open components are precisely the components of charge one.
Each has a unique mark of each matching, and the two marks coincide
exactly for a singleton component. -/
theorem open_components (hπ : Valid X π) (hτ : Valid X τ) :
    OpenComponents X π τ := by
  refine ⟨openPaths_card hπ hτ,?_⟩
  intro u hu
  have he := component_mem_openPaths_iff hπ hτ hu
  refine ⟨he,?_⟩
  intro ho
  have hc := he.mp ho
  obtain ⟨hp,ht⟩ := component_marks_card hπ hτ hu
  have hp1 : (marks X π ∩ holes (component π τ u)).card = 1 := by omega
  have ht1 : (marks X τ ∩ holes (component π τ u)).card = 1 := by omega
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hp1
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp ht1
  refine ⟨x,y,hx,hy,component_card_eq_one_iff (X := X) ?_ ?_⟩
  · rw [hx]
    exact Finset.mem_singleton_self _
  · rw [hy]
    exact Finset.mem_singleton_self _

/-- The deterministic component assertion in `GainBound`. -/
theorem matchings_open_components (X : Config A) :
    ∀ π ∈ matchings X, ∀ τ ∈ matchings X, OpenComponents X π τ := by
  intro π hπ τ hτ
  exact open_components (Finset.mem_filter.mp hπ).2 (Finset.mem_filter.mp hτ).2

end Match

end FromZero
