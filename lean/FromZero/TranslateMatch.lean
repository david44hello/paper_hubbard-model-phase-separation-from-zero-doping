-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Signed
public import FromZero.PairCut
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Translated
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match
variable {d : Dim} {L : ℕ}

def occ (t : V d L) (X : Occupation d L) :=
  X.map (Spin.shiftO (d := d) t).toEmbedding

def edge (t : V d L) (p : V d L × V d L) := (t+p.1,t+p.2)

def matching (t : V d L) (π : Pairs (V d L)) :=
  π.image (edge (d := d) t)

lemma edge_inj (t : V d L) : Function.Injective (edge (d := d) t) := by
  intro p q h
  exact Prod.ext (add_left_cancel (Prod.mk.inj h).1) (add_left_cancel (Prod.mk.inj h).2)

lemma occ_mem (t : V d L) (x : V d L) (i : Fin 2) (X : Occupation d L) :
    (t+x,i) ∈ occ (d := d) t X ↔ (x,i) ∈ X := by
  change Spin.shiftO (d := d) t (x,i) ∈ X.map (Spin.shiftO (d := d) t).toEmbedding ↔ _
  simp

lemma occ_inverse (t : V d L) (X : Occupation d L) :
    occ (d := d) (-t) (occ (d := d) t X) = X := by
  ext ⟨x,i⟩
  have h := occ_mem (d := d) (-t) (t+x) i (occ (d := d) t X)
  simpa only [neg_add_cancel_left,occ_mem (d := d) t] using h

lemma matching_inverse (t : V d L) (π : Pairs (V d L)) :
    matching (d := d) (-t) (matching (d := d) t π) = π := by
  rw [matching,matching,Finset.image_image]
  have he : edge (d := d) (-t) ∘ edge (d := d) t = id := by
    funext p
    simp [edge]
  rw [he,Finset.image_id]

variable [NeZero L]

lemma holes_shift (t : V d L) (X : Occupation d L) :
    holes (defects (d := d) (occ (d := d) t X)) =
      (holes (defects (d := d) X)).image (t+·) := by
  rw [extract_holes,extract_holes]
  ext y
  obtain ⟨x,rfl⟩ := (Equiv.addLeft t).surjective y
  simp [emptySites,Spin.add_left_app,occ_mem]

lemma doubles_shift (t : V d L) (X : Occupation d L) :
    doubles (defects (d := d) (occ (d := d) t X)) =
      (doubles (defects (d := d) X)).image (t+·) := by
  rw [extract_doubles,extract_doubles]
  ext y
  obtain ⟨x,rfl⟩ := (Equiv.addLeft t).surjective y
  simp [doublons,Spin.add_left_app,occ_mem]

lemma shift_valid (t : V d L) {X : Occupation d L} {π : Pairs (V d L)}
    (h : Valid (defects (d := d) X) π) :
    Valid (defects (d := d) (occ (d := d) t X)) (matching (d := d) t π) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [doubles_shift,← h.1,matching,Finset.image_image,Finset.image_image]
    rfl
  · rw [holes_shift,matching,Finset.image_image]
    have he := Finset.image_subset_image (f := (t+·)) h.2.1
    rw [Finset.image_image] at he
    exact he
  · intro p hp q hq he
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp (show p ∈ matching (d := d) t π from hp)
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp (show q ∈ matching (d := d) t π from hq)
    exact congrArg (edge (d := d) t) (h.2.2.1 hp' hq' (add_left_cancel he))
  · intro p hp q hq he
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp (show p ∈ matching (d := d) t π from hp)
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp (show q ∈ matching (d := d) t π from hq)
    exact congrArg (edge (d := d) t) (h.2.2.2 hp' hq' (add_left_cancel he))

lemma shift_set (t : V d L) (X : Occupation d L) :
    matchings (defects (d := d) (occ (d := d) t X)) =
      (matchings (defects (d := d) X)).image (matching (d := d) t) := by
  ext π
  simp only [matchings,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    have hv := shift_valid (-t) h
    rw [occ_inverse] at hv
    exact ⟨_,hv,by simpa using matching_inverse (d := d) (-t) π⟩
  · rintro ⟨τ,ht,rfl⟩
    exact shift_valid _ ht

lemma shift_weight (t : V d L) (X : Occupation d L) (π : Pairs (V d L)) :
    weight (bare (d := d)) (defects (d := d) (occ (d := d) t X)) false (matching (d := d) t π) =
      weight (bare (d := d)) (defects (d := d) X) false π := by
  simp only [weight,Bool.false_eq_true,ite_false,mul_one,Finset.prod_const_one,matching]
  rw [Finset.prod_image (edge_inj (d := d) t).injOn]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [edge,bare,law,kernel,distance]

theorem shift_mean (t : V d L) (X : Occupation d L) (f : Pairs (V d L) → ℝ) :
    mean (bare (d := d)) (defects (d := d) (occ (d := d) t X)) false f =
    mean (bare (d := d)) (defects (d := d) X) false (fun π => f (matching (d := d) t π)) := by
  have hi : Function.Injective (matching (d := d) t) :=
    Function.LeftInverse.injective (g := matching (d := d) (-t)) (matching_inverse t)
  simp only [mean,partition,shift_set,Finset.sum_image hi.injOn,shift_weight]

end FromZero.Translated
