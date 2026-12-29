-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ClipTerms
public import ExactHubbard.ShiftBoundary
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

open Spin Coherent
variable {D₀ : Setup} {m p b η : ℝ} {s : V d L}

/-- The onsite energy uses the two vacancy contributions from each
bond symmetrically. Their cancellation on a cut is needed below. -/
def localShare (Z : Potential d L) (U m : ℝ) (f : Ensemble d L) (x : V d L) :=
  Join.atom f U (background d U) m 0 x + (∑ y, Join.link f U x y) +
    share (termPrice Z U f) x

lemma empty_term (hz : Z.good U C ε r) (f : Ensemble d L) : termPrice Z U f ∅ = 0 := by
  rw [termPrice,hz.1.zero,hz.2.2.2.1.zero,avg_zero,add_zero,mul_zero]

lemma share_total (hz : Z.good U C ε r) (m : ℝ) (f : Ensemble d L) :
    ∑ x, localShare Z U m f x = box Z U m f Finset.univ := by
  rw [box,show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp]
  simp only [localShare,Finset.sum_add_distrib,share_all _ (empty_term hz f)]

lemma moved_avg (s : V d L) (f : Ensemble d L) {P Q : Op d L}
    (h : Transports (shiftO (d := d) s) (canonical (d := d) s) P Q) :
    (moved f s).avg P = f.avg Q :=
  Finset.sum_congr rfl fun i _ => h.eval (permute_valid _) (f.v i)

lemma moved_double (s x : V d L) (f : Ensemble d L) :
    (moved f s).avg (doubleOp x) = f.avg (doubleOp (s+x)) :=
  moved_avg s f (shift_double (permute_valid _) x)

lemma moved_empty (s x : V d L) (f : Ensemble d L) :
    (moved f s).avg (emptyOp x) = f.avg (emptyOp (s+x)) :=
  moved_avg s f (shift_empty (permute_valid _) x)

lemma moved_link (s x y : V d L) (f : Ensemble d L) (U : ℝ) :
    Join.link (moved f s) U x y = Join.link f U (s+x) (s+y) := by
  have ha : (torusGraph d.toNat L).Adj (s+x) (s+y) ↔ (torusGraph d.toNat L).Adj x y := by
    simp [torusGraph,add_assoc]
  by_cases h : (torusGraph d.toNat L).Adj x y
  · rw [Join.link_eq _ _ h,Join.link_eq _ _ (ha.mpr h),moved_empty,moved_empty,
      moved_avg s f (shift_pinch (permute_valid _) x y),
      moved_avg s f (translate_singlet (permute_valid _) x y)]
  rw [Join.link_off _ _ _ _ h,Join.link_off _ _ _ _ (mt ha.mp h)]

lemma moved_share (hz : Z.good U C ε r) (hs : fourShift (d := d) s)
    (f : Ensemble d L) (m : ℝ) (x : V d L) :
    localShare Z U m (moved f s) x = localShare Z U m f (s+x) := by
  have hterm (B : SetOfSites d L) : termPrice Z U (moved f s) B =
      termPrice Z U f (shiftS (d := d) s B) := by
    rw [termPrice,termPrice,moved_avg s f (hz.2.2.1 s hs _ (permute_valid _) B),
      moved_avg s f (hz.2.2.2.2.2.1 s hs _ (permute_valid _) B)]
  have he : (∑ y, Join.link (moved f s) U x y) = ∑ y, Join.link f U (s+x) y := by
    rw [← Equiv.sum_comp (Equiv.addLeft s) (Join.link f U (s+x))]
    exact Finset.sum_congr rfl fun y _ => moved_link s x y f U
  rw [localShare,localShare,he,share_map (Equiv.addLeft s) hterm,Join.atom,Join.atom,
    moved_double,moved_empty]
  rfl

end FromZero.Patch
