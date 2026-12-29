-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MoveBond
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

open Spin
variable {t : V d L} {u : Occupation d L → ℝ}


lemma shift_edges (hu : shiftSigns (d := d) t u) (U : ℝ) (x : V d L) :
    Transports (shiftO (d := d) t) u (edges d U x) (edges d U (t+x)) := by
  rw [edges,edges,← Equiv.sum_comp (Equiv.addLeft t) (bondAt d U (t+x))]
  refine (Transports.sumOn _ _ _ ?_).smul _
  intro y
  have ha : (torusGraph d.toNat L).Adj (t+x) (t+y) ↔ (torusGraph d.toNat L).Adj x y := by
    simp [torusGraph,add_assoc]
  rw [add_left_app (d := d) t y]
  by_cases h : (torusGraph d.toNat L).Adj x y
  · rw [bondAt,bondAt,ite_eq_left h,ite_eq_left (ha.mpr h)]
    exact (shift_pinch hu x y).sub ((translate_singlet hu x y).smul _)
  rw [bondAt,bondAt,ite_eq_right h,ite_eq_right (mt ha.mp h)]
  exact Transports.zero _ _

lemma shift_portion (hu : shiftSigns (d := d) t u) (ht : fourShift (d := d) t)
    (hp : periodic F) (x : V d L) :
    Transports (shiftO (d := d) t) u (portion F x) (portion F (t+x)) := by
  let f (S : SetOfSites d L) := if t+x ∈ S then (S.card:ℂ)⁻¹ • F S else 0
  change Transports _ _ _ (∑ S, f S)
  rw [← Equiv.sum_comp (shiftS (d := d) t) f,portion]
  refine Transports.sumOn _ _ _ fun S => ?_
  have hmem : t+x ∈ shiftS (d := d) t S ↔ x ∈ S := by
    rw [Circuit.mem_shiftS_iff]
    simp
  have hcard : (shiftS (d := d) t S).card = S.card := Finset.card_map _
  simp only [f,hmem,hcard]
  split
  · exact (hp t ht u hu S).smul _
  exact Transports.zero _ _

lemma shift_star (hz : Z.good U C ε r) (hu : shiftSigns (d := d) t u)
    (ht : fourShift (d := d) t) (μ : ℝ) (x : V d L) :
    Transports (shiftO (d := d) t) u (starOp Z U μ x) (starOp Z U μ (t+x)) :=
  (((shift_onSite hu x U μ).add (shift_portion hu ht hz.2.2.1 x)).add
    (shift_portion hu ht hz.2.2.2.2.2.1 x)).add (shift_edges hu U x)

def translated (t : V d L) (f : Ensemble d L) : Ensemble d L :=
  ⟨f.n,fun i => shiftBy d t (f.v i), by
    simp only [shiftBy,pull_norm (validChoice d t)]
    exact f.unit⟩

lemma shift_avg (f : Ensemble d L) {Q R : Op d L}
    (h : Transports (shiftO (d := d) t) (signChoice d t) Q R) :
    (translated t f).avg Q = f.avg R := by
  change (∑ i, expect Q (shiftBy d t (f.v i))) = ∑ i, expect R (f.v i)
  exact Finset.sum_congr rfl fun i _ => h.eval (validChoice d t) _

lemma shift_count (f : Ensemble d L) (x t : V d L) :
    count (translated t f) x = count f (t+x) :=
  congrArg₂ (· + ·) (shift_avg f (shift_empty (validChoice d t) x))
    (shift_avg f (shift_double (validChoice d t) x))

lemma shift_site (hz : Z.good U C ε r) (ht : fourShift (d := d) t)
    (μ : ℝ) (f : Ensemble d L) (x : V d L) :
    siteEnergy Z U μ (translated t f) x = siteEnergy Z U μ f (t+x) := by
  rw [siteEnergy,shift_avg f (shift_star hz (validChoice d t) ht μ x)]
  rfl

end FromZero.Patch
