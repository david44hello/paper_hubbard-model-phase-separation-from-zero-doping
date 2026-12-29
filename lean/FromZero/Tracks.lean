-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MoveDecomposition
public import FromZero.MoveTriangle
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

/-- A route with its explicit action on all subsets. -/
inductive Tracks {A : Type} [DecidableEq A] (Q : Finset A) (B : Config A)
    (dist : A → A → ℝ) (r : ℕ) :
    Config A → Config A → ℕ → (Config A → Config A) → Prop where
  | refl (X) : Tracks Q B dist r X X 0 id
  | step {X Y : Config A} {j : ℕ} {f : Config A → Config A} (u : Defect A) (z : A)
      (hu : u.2 ∈ Q) (hz : z ∈ Q) (hm : nearMove dist r X u z)
      (hs : u ∉ B) (ht : (u.1,z) ∉ B)
      (hr : Tracks Q B dist r (X.image (move u z)) Y j f) :
      Tracks Q B dist r X Y (j+1) (fun S => f (S.image (move u z)))

variable {A : Type} [DecidableEq A] {Q : Finset A} {B X Y : Config A}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A}

lemma Route.track (h : Route Q B dist r X Y j) :
    ∃ f, Tracks Q B dist r X Y j f := by
  induction h with
  | refl => exact ⟨_,.refl _⟩
  | step u z hu hz hm hs ht _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_,.step u z hu hz hm hs ht hf⟩

lemma Tracks.aligns (h : Tracks Q B dist r X Y j f) : Aligns X Y f := by
  induction h with
  | refl => exact ⟨rfl,fun _ h => h,fun _ _ _ _ h => h⟩
  | step u z _ _ _ _ _ _ ih =>
    have hm {S : Config A} {D : Config A} (hs : S ∈ D.powerset) :
        S.image (move u z) ∈ (D.image (move u z)).powerset :=
      Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hs))
    refine ⟨by simpa only [Finset.image_empty] using ih.1,
      fun S hS => ih.2.1 _ (hm hS),?_⟩
    intro S hS T hT he
    have hh := ih.2.2 (hm hS) (hm hT) he
    simpa only [image_move_involutive] using congrArg (fun U => U.image (move u z)) hh

lemma move_fixed_of_ne {v : Defect A} (hs : v ≠ u) (ht : v ≠ (u.1,z)) :
    move u z v = v := by
  refine Prod.ext rfl ?_
  change (if v.1 = u.1 then Equiv.swap u.2 z v.2 else v.2) = v.2
  split
  next hb =>
    exact Equiv.swap_apply_of_ne_of_ne (fun he => hs (Prod.ext hb he))
      (fun he => ht (Prod.ext hb he))
  rfl

lemma move_reserved (hs : u ∉ B) (ht : (u.1,z) ∉ B) : B.image (move u z) = B :=
  by
    conv_rhs => rw [← Finset.image_id (s := B)]
    refine Finset.image_congr fun v hv => ?_
    exact move_fixed_of_ne (u := u) (z := z) (v := v)
      (fun he => hs (he ▸ hv)) (fun he => ht (he ▸ hv))

lemma Tracks.enlarge (h : Tracks Q B dist r X Y j f) :
    Tracks Q B dist r (X ∪ B) (Y ∪ B) j f := by
  induction h with
  | refl => exact .refl _
  | step u z hu hz hm hs ht _ ih =>
    refine .step u z hu hz ⟨Finset.mem_union_left _ hm.1,
      fun hv => (Finset.mem_union.mp hv).elim hm.2.1 ht,hm.2.2⟩ hs ht ?_
    rw [Finset.image_union,move_reserved hs ht]
    exact ih

def onSites (Q : Finset A) : Config A := (Finset.univ : Finset Bool) ×ˢ Q

omit [DecidableEq A] in
lemma mem_onSites {v : Defect A} : v ∈ onSites Q ↔ v.2 ∈ Q := by simp [onSites]

lemma move_onSites (hu : u.2 ∈ Q) (hz : z ∈ Q) :
    (onSites Q).image (move u z) = onSites Q := by
  ext v
  rw [mem_image_move]
  by_cases h : v = u
  · subst v
    rw [move_self,mem_onSites,mem_onSites]
    exact iff_of_true hz hu
  by_cases h' : v = (u.1,z)
  · subst v
    rw [move_target,mem_onSites,mem_onSites]
    exact iff_of_true hu hz
  rw [move_fixed_of_ne h h']

end FromZero.Match
