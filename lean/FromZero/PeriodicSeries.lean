-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Circuit
public import ExactHubbard.Assembly
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit
variable {d : Dim} {L : ℕ} [NeZero L]
variable {A B V₀ : Family d L} {T : ℕ → Family d L}

lemma periodic_of_covariant (ha : Covariant A) : periodic A :=
  fun t _ => ha t

lemma periodic_zero : periodic (0 : Family d L) :=
  fun _ _ _ _ _ => Spin.Transports.zero _ _

lemma periodic_add (ha : periodic A) (hb : periodic B) : periodic (A+B) :=
  fun t ht u hu S => (ha t ht u hu S).add (hb t ht u hu S)

lemma periodic_sub (ha : periodic A) (hb : periodic B) : periodic (A-B) :=
  fun t ht u hu S => (ha t ht u hu S).sub (hb t ht u hu S)

lemma periodic_smul (ha : periodic A) (z : ℂ) : periodic (z • A) :=
  fun t ht u hu S => (ha t ht u hu S).smul z

lemma periodic_neg (ha : periodic A) : periodic (-A) := by
  simpa only [neg_one_smul] using periodic_smul ha (-1)

lemma periodic_sum {ι : Type*} (s : Finset ι) (F : ι → Family d L)
    (hf : ∀ i ∈ s, periodic (F i)) : periodic (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact periodic_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact periodic_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma periodic_linear_combination {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (F : ι → Family d L) (hf : ∀ i ∈ s, periodic (F i)) :
    periodic (∑ i ∈ s, c i • F i) :=
  periodic_sum s (fun i => c i • F i) (fun i hi => periodic_smul (hf i hi) (c i))

/-- Selecting one color preserves periodicity whenever the coloring
is invariant under four-shifts. -/
lemma periodic_color {ι : Type*} [DecidableEq ι] (ha : periodic A)
    {col : SetOfSites d L → ι}
    (hc : ∀ t : V d L, fourShift (d := d) t → ∀ S,
      col (Spin.shiftS (d := d) t S) = col S) (i : ι) :
    periodic (fun S => if col S = i then A S else 0) := by
  intro t ht u hu S
  simp only [hc t ht S]
  split
  · exact ha t ht u hu S
  · exact Spin.Transports.zero _ _

lemma periodic_diag (ha : periodic A) : periodic (diag A) := by
  intro t ht u hu S
  rw [BeforeCut.diag_apply,BeforeCut.diag_apply,pinchDoublons,pinchDoublons,
    show (Spin.shiftS (d := d) t S).card = S.card from Finset.card_map _]
  exact Spin.Transports.sumOn _ _ _ fun j =>
    (((transport_localDoublonProj t u S j).mul (ha t ht u hu S)).mul
      (transport_localDoublonProj t u S j))

lemma periodic_high (ha : periodic A) : periodic (high A) :=
  periodic_sub ha (periodic_diag ha)

lemma periodic_inverseD (ha : periodic A) :
    periodic (fun S => inverseD S (A S)) :=
  fun t ht u hu S => transport_inverseD (S := S) (ha t ht u hu S)

lemma periodic_generator (ha : periodic A) (U : ℝ) :
    periodic (generator U A) :=
  periodic_smul (periodic_inverseD ha) ((U⁻¹ : ℝ) : ℂ)

/-- Reindex both supports by the same four-shift. The union and
nonempty intersection conditions are preserved by this bijection. -/
lemma periodic_bracket (ha : periodic A) (hb : periodic B) :
    periodic (bracket A B) := by
  intro t ht u hu S
  let e := Spin.shiftS (d := d) t
  let f := fun X Y : SetOfSites d L =>
    if X ∪ Y = e S ∧ (X ∩ Y).Nonempty then A X * B Y - B Y * A X else 0
  have he : BeforeCut.bracket A B (e S) = ∑ X, ∑ Y, f (e X) (e Y) := by
    have h (x : SetOfSites d L) : (∑ y, f (e x) (e y)) = ∑ y, f (e x) y :=
      Equiv.sum_comp e (f (e x))
    simp_rw [h]
    exact (Equiv.sum_comp e (fun x => ∑ y, f x y)).symm
  rw [he,BeforeCut.bracket]
  refine Spin.Transports.sumOn _ _ _ fun X =>
    Spin.Transports.sumOn _ _ _ fun Y => ?_
  have hu' : e X ∪ e Y = e (X ∪ Y) :=
    (Finset.map_union X Y (f := (Equiv.addLeft t).toEmbedding)).symm
  have hi : e X ∩ e Y = e (X ∩ Y) :=
    (Finset.map_inter X Y (f := (Equiv.addLeft t).toEmbedding)).symm
  have hm : (e (X ∩ Y)).Nonempty ↔ (X ∩ Y).Nonempty := Finset.map_nonempty
  unfold f
  simp only [hu',hi,hm,Equiv.apply_eq_iff_eq]
  split
  · exact ((ha t ht u hu X).mul (hb t ht u hu Y)).sub
      ((hb t ht u hu Y).mul (ha t ht u hu X))
  · exact Spin.Transports.zero _ _

lemma periodic_adPower (ha : periodic A) (hb : periodic B) (k : ℕ) :
    periodic (adPower A B k) := by
  induction k with
  | zero => exact hb
  | succ _ ih => exact periodic_bracket ha ih

/-- Periodicity passes to a supportwise convergent series by applying
the continuous shift map to the series on the translated support. -/
lemma periodic_of_sumsTo (hs : SumsTo T A) (ht : ∀ k, periodic (T k)) :
    periodic A := by
  intro t ht' u hu S ψ
  have h1 := hs.applied S (Spin.pull (Spin.shiftO (d := d) t) u ψ)
  have h2 := (shiftMap t u).hasSum (hs.applied (Spin.shiftS (d := d) t S) ψ)
  have he (k : ℕ) : T k S (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
      shiftMap t u (T k (Spin.shiftS (d := d) t S) ψ) :=
    ht k t ht' u hu S ψ
  simp_rw [he] at h1
  exact h1.unique h2

lemma periodic_familySum (hs : SumsTo T (familySum T))
    (ht : ∀ k, periodic (T k)) : periodic (familySum T) :=
  periodic_of_sumsTo hs ht

lemma periodic_series_tail (hs : SumsTo T A) (ht : ∀ k, periodic (T k))
    (j : ℕ) : periodic (A - ∑ k ∈ Finset.range j, T k) :=
  periodic_of_sumsTo (hs.drop j) (fun k => ht (k+j))

lemma periodic_probeTerm (ha : periodic A) (hb : periodic B) (k : ℕ) :
    periodic (probeTerm A B k) :=
  periodic_smul (periodic_adPower ha hb k) (k.factorial : ℂ)⁻¹

lemma periodic_probeImage (ha : periodic A) (hb : periodic B)
    (hs : SumsTo (probeTerm A B) (probeImage A B)) :
    periodic (probeImage A B) :=
  periodic_of_sumsTo hs (periodic_probeTerm ha hb)

/-- Both iterated commutators in a correction coefficient transform
under the same four-shift. -/
lemma periodic_corrTerm (ha : periodic A) (hb : periodic B)
    (hv : periodic V₀) (k : ℕ) : periodic (corrTerm A B V₀ k) :=
  periodic_sub
    (periodic_smul (periodic_adPower ha hb k) (k.factorial : ℂ)⁻¹)
    (periodic_smul (periodic_adPower ha hv k) ((k+1).factorial : ℂ)⁻¹)

/-- Periodicity of the exact correction for one circuit layer,
assuming convergence of its family-valued series. -/
theorem periodic_corrSum (ha : periodic A) (hb : periodic B)
    (hv : periodic V₀)
    (hs : SumsTo (corrTerm A B V₀) (familySum (corrTerm A B V₀))) :
    periodic (familySum (corrTerm A B V₀)) :=
  periodic_familySum hs (periodic_corrTerm ha hb hv)

/-- Removing any finite Taylor polynomial preserves periodicity
of the correction remainder. -/
theorem periodic_corr_tail (ha : periodic A) (hb : periodic B)
    (hv : periodic V₀)
    (hs : SumsTo (corrTerm A B V₀) (familySum (corrTerm A B V₀)))
    (j : ℕ) :
    periodic (familySum (corrTerm A B V₀) -
      ∑ k ∈ Finset.range j, corrTerm A B V₀ k) :=
  periodic_series_tail hs (periodic_corrTerm ha hb hv) j

lemma periodic_stepTerm (ha : periodic A) (U : ℝ) (k : ℕ) :
    periodic (stepTerm U A k) :=
  periodic_corrTerm (periodic_generator ha U) ha (periodic_high ha) k

lemma periodic_rotate (ha : periodic A) (U : ℝ)
    (hs : SumsTo (stepTerm U A) (rotate U A)) :
    periodic (rotate U A) :=
  periodic_of_sumsTo hs (periodic_stepTerm ha U)

/-- Propagate periodicity through a finite sequence of corrections.
The generators and the families removed at each step may have only
four-shift symmetry. -/
theorem periodic_corr_layers {G F W : ℕ → Family d L} {n : ℕ}
    (h₀ : periodic (F 0))
    (hg : ∀ j ≤ n, periodic (G j))
    (hw : ∀ j ≤ n, periodic (W j))
    (hs : ∀ j ≤ n, SumsTo (corrTerm (G j) (F j) (W j)) (F (j+1))) :
    ∀ j ≤ n+1, periodic (F j) := by
  intro j hj
  induction j with
  | zero => exact h₀
  | succ j ih =>
    have hj' : j ≤ n := Nat.le_of_succ_le_succ hj
    exact periodic_of_sumsTo (hs j hj')
      (periodic_corrTerm (hg j hj') (ih (by omega)) (hw j hj'))

/-- The periodicity clause for the error family in `Expansion`,
given the successive correction identities starting from hopping. -/
theorem periodic_expansion_remainder {G F W : ℕ → Family d L} {n : ℕ}
    (U : ℝ) (h₀ : F 0 = (hops : Family d L))
    (hg : ∀ j ≤ n, periodic (G j))
    (hw : ∀ j ≤ n, periodic (W j))
    (hs : ∀ j ≤ n, SumsTo (corrTerm (G j) (F j) (W j)) (F (j+1))) :
    periodic (F (n+1) - second d L U) := by
  have hh : periodic (hops : Family d L) := periodic_of_covariant covariant_hops
  have hf : periodic (F 0) := by
    rw [h₀]
    exact hh
  have ht := periodic_corr_layers (G := G) (F := F) (W := W) (n := n)
    hf hg hw hs (n+1) le_rfl
  rw [← first_two d L U]
  exact periodic_sub ht
    (periodic_diag (periodic_add (periodic_stepTerm hh U 0)
      (periodic_stepTerm hh U 1)))

end Circuit

end FromZero
