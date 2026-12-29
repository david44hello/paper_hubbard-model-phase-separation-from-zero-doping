-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RegionalJoin
public import FromZero.AllOrigins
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


lemma shift_double (hu : shiftSigns (d := d) t u) (x : V d L) :
    Transports (shiftO (d := d) t) u (doubleOp x) (doubleOp (t+x)) :=
  (transport_bilinear hu (x,0) (x,0)).mul (transport_bilinear hu (x,1) (x,1))

lemma shift_empty (hu : shiftSigns (d := d) t u) (x : V d L) :
    Transports (shiftO (d := d) t) u (emptyOp x) (emptyOp (t+x)) :=
  ((Transports.one _ _).sub (transport_bilinear hu (x,0) (x,0))).mul
    ((Transports.one _ _).sub (transport_bilinear hu (x,1) (x,1)))

lemma shift_onSite (hu : shiftSigns (d := d) t u) (x : V d L) (U μ : ℝ) :
    Transports (shiftO (d := d) t) u (onSite d U μ x) (onSite d U μ (t+x)) :=
  ((shift_double hu x).smul _).add (((shift_empty hu x).sub (shift_double hu x)).smul _)

lemma shift_double_proj (t : V d L) (u : Occupation d L → ℝ) (A : SetOfSites d L) (k : ℕ) :
    Transports (shiftO (d := d) t) u (localDoublonProj A k)
      (localDoublonProj (shiftS (d := d) t A) k) := by
  exact transport_localDoublonProj t u A k

lemma shift_pinch (hu : shiftSigns (d := d) t u) (x y : V d L) :
    Transports (shiftO (d := d) t) u (bondHopD x y) (bondHopD (t+x) (t+y)) := by
  have hp : shiftS (d := d) t {x,y} = {t+x,t+y} := by
    change Finset.map _ _ = _
    simp
  have hn (k : ℕ) := shift_double_proj t u {x,y} k
  rw [hp] at hn
  have hraw := Transports.sumOn Finset.univ _ _ (fun σ : Fin 2 =>
    (transport_bilinear hu (x,σ) (y,σ)).add (transport_bilinear hu (y,σ) (x,σ)))
  have hn' := (Transports.zero _ _).sub hraw
  simp only [zero_sub] at hn'
  have hcard : ({x,y} : SetOfSites d L).card = ({t+x,t+y} : SetOfSites d L).card := by
    rw [← hp]
    exact (Finset.card_map _).symm
  rw [bondHopD,bondHopD,pinchDoublons,pinchDoublons,hcard]
  exact Transports.sumOn _ _ _ fun k => ((hn k).mul hn').mul (hn k)

end FromZero.Patch
