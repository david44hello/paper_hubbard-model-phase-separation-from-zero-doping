-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SplicePenalty
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X : Config A} {π : Pairs A} {a b x y : A} {u : Defect A}

def splice (a b : A) (π : Pairs A) (x : A) :=
  movePairs (false,a) x (insert (a,b) π)

omit [Fintype A] in
lemma splice_mem (a b x : A) (π : Pairs A) (v w : A) :
    (v,w) ∈ splice a b π x ↔ (v = x ∧ w = b) ∨ (Equiv.swap a x v,w) ∈ π := by
  have h : (v,w) ∈ splice a b π x ↔
      movePair (false,a) x (v,w) ∈ insert (a,b) π := by
    rw [splice,movePairs_eq_image]
    constructor
    · intro hp
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hp
      rw [← he,movePair_involutive (false,a) x p]
      exact hp
    · exact fun hp => Finset.mem_image.mpr ⟨_,hp,movePair_involutive (false,a) x _⟩
  have hs : Equiv.swap a x v = a ↔ v = x := by
    constructor
    · intro h
      apply (Equiv.swap a x).injective
      rw [h,Equiv.swap_apply_right]
    · rintro rfl
      simp
  rw [h]
  simp [movePair,moveSite_eq,hs]

lemma splice_inj (hπ : Valid X π) (hb : (true,b) ∉ X) (a : A) :
    Function.Injective (splice a b π) := by
  intro x y he
  have h : (x,b) ∈ splice a b π y := he ▸ (splice_mem a b x π x b).mpr (.inl ⟨rfl,rfl⟩)
  rcases (splice_mem a b y π x b).mp h with h|h
  · exact h.1
  have hd : b ∈ doubles X := hπ.1 ▸ Finset.mem_image_of_mem Prod.snd h
  exact (hb (Finset.mem_filter.mp hd).2).elim

lemma splice_hit (hπ : Valid X π) (ha : (false,a) ∉ X) (hb : (true,b) ∉ X)
    (hu : u ∈ X) (hh : hits (splice a b π x) u {(false,a),(true,b)}) :
    x ≠ a ∧ (u = (false,x) ∨ ∃ y, u = (true,y) ∧ (x,y) ∈ π) := by
  obtain ⟨v,hv,h⟩ := hh
  rcases u with ⟨i,z⟩
  rcases Finset.mem_insert.mp hv with rfl|hv
  · simp [incident] at h
    obtain ⟨rfl,h⟩ := h
    have hp : (x,z) ∈ π := by
      rcases (splice_mem a b x π a z).mp h with h|h
      · exact (hb (h.2 ▸ hu)).elim
      simpa using h
    have h₀ : (false,x) ∈ X :=
      (Finset.mem_filter.mp (hπ.2.1 (Finset.mem_image_of_mem Prod.fst hp))).2
    exact ⟨fun e => ha (e ▸ h₀),Or.inr ⟨z,rfl,hp⟩⟩
  obtain rfl := Finset.mem_singleton.mp hv
  simp [incident] at h
  obtain ⟨rfl,h⟩ := h
  rcases (splice_mem a b x π z b).mp h with h|h
  · obtain ⟨rfl,_⟩ := h
    exact ⟨fun e => ha (e ▸ hu),Or.inl rfl⟩
  have hd : b ∈ doubles X := hπ.1 ▸ Finset.mem_image_of_mem Prod.snd h
  exact (hb (Finset.mem_filter.mp hd).2).elim

lemma splice_hit_unique (hπ : Valid X π) (ha : (false,a) ∉ X) (hb : (true,b) ∉ X)
    (hu : u ∈ X) (hh : hits (splice a b π x) u {(false,a),(true,b)})
    (hh' : hits (splice a b π y) u {(false,a),(true,b)}) : x = y := by
  rcases (splice_hit hπ ha hb hu hh).2 with rfl|⟨z,rfl,hz⟩
  · simpa using (splice_hit hπ ha hb hu hh').2
  rcases (splice_hit hπ ha hb hu hh').2 with h|⟨z',he,hz'⟩
  · simp at h
  change (true,z) = (true,z') at he
  have hzz : z = z' := congrArg Prod.snd he
  have he' := hπ.2.2.1 hz hz' hzz
  exact congrArg Prod.fst he'

lemma splice_hit_penalty (W : Weights A) (z : A) (hπ : Valid X π)
    (ha : (false,a) ∉ X) (hb : (true,b) ∉ X)
    (hu : u ∈ X) (hh : hits (splice a b π x) u {(false,a),(true,b)}) :
    penalty W (false,x) z X π = penalty W u z X π := by
  rcases (splice_hit hπ ha hb hu hh).2 with rfl|⟨y,rfl,hy⟩
  · rfl
  rw [penalty_hole W z hπ hy,penalty_double W z hπ hy]

end FromZero.Match
