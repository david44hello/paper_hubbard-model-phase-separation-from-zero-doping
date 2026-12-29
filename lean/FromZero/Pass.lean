-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Schedule
public import FromZero.ColorLayers
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Circuit
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ} {F : Family d L}

abbrev GatePair (d : Dim) (L : ℕ) [NeZero L] := Family d L × Family d L

/-- Local conditions on the generator and the interaction removed by it. -/
structure Allowed (U : ℝ) (p : GatePair d L) : Prop where
  layer : Layer p.1
  supp : SupportedFamily p.1
  sym : periodic p.1
  removed : SupportedFamily p.2 ∧ Hermitian p.2 ∧ periodic p.2 ∧ boundedSize 3 p.2
  cancel : AdSeries.ad (clTotal p.1) (BeforeCut.penalty d L U) = -clTotal p.2

def piece (hL : 4 ∣ L) (U : ℝ) (F : Family d L) (i : Fin (colorCount d)) : GatePair d L :=
  (colorPiece hL (generator U F) i, colorPiece hL (high F) i)

def pass (hL : 4 ∣ L) (U : ℝ) (F : Family d L) :=
  List.ofFn (piece hL U F)

lemma pass_length (hL : 4 ∣ L) (U : ℝ) (F : Family d L) :
    (pass hL U F).length = colorCount d := List.length_ofFn

lemma pass_sum (hL : 4 ∣ L) (U : ℝ) (F : Family d L) :
    ((pass hL U F).map Prod.fst).sum = generator U F ∧
    ((pass hL U F).map Prod.snd).sum = high F := by
  simp only [pass,List.map_ofFn,List.sum_ofFn,Function.comp_def,piece,sum_colorPiece,and_self]

lemma piece_valid (hL : 4 ∣ L) (hu : 0 < U) (h : Regular F) (hz : boundedSize 3 F)
    (i : Fin (colorCount d)) : Allowed U (piece hL U F i) := by
  have hp : periodic F := periodic_of_covariant h.trans
  have hg (S : SetOfSites d L) (hn : generator U F S ≠ 0) : S.card ≤ 3 := by
    by_contra! hs
    exact hn (by simp [generator,hz S hs,inverseD_zero])
  refine ⟨colorPiece_layer hL (h.support.generate U) (generator_skew h.symm) hg i,
    colorPiece_supported hL (h.support.generate U) i,
    colorPiece_periodic hL (periodic_generator hp U) i,
    ⟨colorPiece_supported hL h.support.off i,colorPiece_hermitian hL h.symm.high i,
      colorPiece_periodic hL (periodic_high hp) i,?_⟩,
    colorPiece_generator_ad hL hu h.support.locality i⟩
  intro S hS
  change colorPiece hL (high F) i S = 0
  simp [colorPiece,high,BeforeCut.diag_apply,hz S hS,pinchDoublons]

lemma pass_valid {hL : 4 ∣ L} (hu : 0 < U) (h : Regular F) (hz : boundedSize 3 F)
    {p : GatePair d L} (hp : p ∈ pass hL U F) :
    Allowed U p ∧ ∀ κ : ℝ, weight κ p.1 ≤ 2/U * weight κ (high F) ∧
      weight κ p.2 ≤ weight κ (high F) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨piece_valid hL hu h hz i, fun κ =>
    ⟨(weight_colorPiece hL κ (generator U F) i).trans (generator_weight F hu κ),
      weight_colorPiece hL κ (high F) i⟩⟩

def entry (l : List (GatePair d L)) (i : ℕ) := l[i]?.getD (0,0)

lemma entry_mem (l : List (GatePair d L)) {i : ℕ} (hi : i < l.length) :
    entry l i ∈ l := by
  rw [entry,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

lemma schedule_of_list {l : List (GatePair d L)} (h : ∀ p ∈ l, Allowed U p)
    {n : ℕ} (hn : n+1 = l.length) :
    Schedule U n (fun j => (entry l j).1) (fun j => (entry l j).2) := by
  have hv (j : ℕ) (hj : j ≤ n) : Allowed U (entry l j) := h _ (entry_mem l (by omega))
  exact ⟨fun j hj => (hv j hj).layer,fun j hj => (hv j hj).supp,fun j hj => (hv j hj).sym,
    fun j hj => (hv j hj).removed,fun j hj => (hv j hj).cancel⟩

end FromZero.Circuit
