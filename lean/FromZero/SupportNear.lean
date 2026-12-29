-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalMove
public import FromZero.FiniteColors
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Match

/-- The Euclidean torus norm of a displacement along one coordinate
is its shortest cyclic coordinate norm. -/
lemma torusDist_single {n L : ℕ} (j : Fin n) (a : ZMod L) :
    torusDist (Pi.single j a : Site n L) = (torusNorm1D a : ℝ) := by
  unfold torusDist torusNorm1D
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, Real.sqrt_sq (Nat.cast_nonneg _)]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- A unit coordinate step has cyclic length at most one, including
the degenerate torus of side one. -/
lemma torusNorm1D_one_le {L : ℕ} [NeZero L] :
    torusNorm1D (1 : ZMod L) ≤ 1 := by
  unfold torusNorm1D
  rw [ZMod.val_one_eq_one_mod]
  exact (min_le_left _ _).trans (Nat.mod_le 1 L)

/-- Both orientations of a nearest-neighbour edge have Euclidean
torus length at most one. Cancellation in `ZMod L` also covers
edges crossing the periodic boundary. -/
lemma distance_le_one_of_adj {d : Dim} {L : ℕ} [NeZero L] {x y : V d L}
    (h : (torusGraph d.toNat L).Adj x y) :
    distance (d := d) x y ≤ 1 := by
  obtain ⟨_,j,hj⟩ := h
  have he : distance (d := d) x y = (torusNorm1D (1 : ZMod L) : ℝ) := by
    unfold distance
    rcases hj with hstep | hstep
    · rw [← neg_sub y x,torusDist_neg,hstep,add_sub_cancel_left,torusDist_single]
    · rw [hstep,add_sub_cancel_left,torusDist_single]
  rw [he]
  exact_mod_cast torusNorm1D_one_le (L := L)

/-- Euclidean torus distance is bounded by the length of any
nearest-neighbour walk between the two sites. -/
lemma distance_le_walk_length {d : Dim} {L : ℕ} [NeZero L] {x y : V d L}
    (p : (torusGraph d.toNat L).Walk x y) :
    distance (d := d) x y ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp [distance_self]
  | @cons x z y h p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one,
      add_comm (p.length : ℝ)]
    exact (distance_triangle (d := d) x z y).trans
      (add_le_add (distance_le_one_of_adj (d := d) h) ih)

/-- A simple path inside a connected set has strictly fewer edges
than the number of sites in the set. -/
lemma distance_lt_card_of_connected {d : Dim} {L : ℕ} [NeZero L]
    {S : SetOfSites d L}
    (hc : ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected)
    {x y : V d L} (hx : x ∈ S) (hy : y ∈ S) :
    distance (d := d) x y < (S.card : ℝ) := by
  obtain ⟨p,hp⟩ := hc.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  have hl : p.length < S.card := by simpa using hp.length_lt
  let i : SimpleGraph.Hom ((torusGraph d.toNat L).induce (S : Set (V d L)))
      (torusGraph d.toNat L) :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  refine (distance_le_walk_length (d := d) (p.map i)).trans_lt ?_
  rw [SimpleGraph.Walk.length_map]
  exact Nat.cast_lt.mpr hl

/-- A connected perturbation support of at most `r` sites has
Euclidean torus diameter at most `r`. -/
theorem local_distance {d : Dim} {L r : ℕ} [NeZero L] {S : SetOfSites d L}
    (hs : Perturbation.Supported (d := d) r S) {x y : V d L} (hx : x ∈ S) (hy : y ∈ S) :
    distance (d := d) x y ≤ r := by
  exact (distance_lt_card_of_connected (d := d) (S := S) hs.2 hx hy).le.trans
    (Nat.cast_le.mpr hs.1)

end Match

end FromZero
