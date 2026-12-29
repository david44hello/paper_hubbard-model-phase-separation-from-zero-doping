-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiniteColors
public import FromZero.Gates
public import FromZero.SupportClosure
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Family d L} {U : ℝ}

/-- Retain exactly the terms whose support has color `i`. -/
def colorPiece (hL : 4 ∣ L) (A : Family d L) (i : Fin (colorCount d)) :
    Family d L :=
  fun S => if supportColor (d := d) hL S = i then A S else 0

lemma colorPiece_ne_zero_iff {hL : 4 ∣ L} {i : Fin (colorCount d)}
    {S : SetOfSites d L} :
    colorPiece hL A i S ≠ 0 ↔ supportColor (d := d) hL S = i ∧ A S ≠ 0 := by
  by_cases h : supportColor (d := d) hL S = i <;> simp [colorPiece,h]

lemma sum_colorPiece_apply (hL : 4 ∣ L) (A : Family d L) (S : SetOfSites d L) :
    (∑ i, colorPiece hL A i S) = A S := by
  simp only [colorPiece,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- The coloring partitions the family before taking operator totals. -/
theorem sum_colorPiece (hL : 4 ∣ L) (A : Family d L) :
    (∑ i, colorPiece hL A i) = A := by
  funext S
  rw [Finset.sum_apply,sum_colorPiece_apply]

lemma sum_total_colorPiece (hL : 4 ∣ L) (A : Family d L) :
    (∑ i, total (colorPiece hL A i)) = total A := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => sum_colorPiece_apply hL A S

lemma sum_clTotal_colorPiece (hL : 4 ∣ L) (A : Family d L) :
    (∑ i, clTotal (colorPiece hL A i)) = clTotal A := by
  unfold clTotal
  rw [← map_sum,sum_total_colorPiece]

/-- Four-shift invariance of the coloring preserves periodicity,
including the fermionic signs in the transport identity. -/
lemma colorPiece_periodic (hL : 4 ∣ L) (ha : periodic A)
    (i : Fin (colorCount d)) : periodic (colorPiece hL A i) := by
  intro t ht u hu S
  simp only [colorPiece,supportColor_shift hL t ht S]
  split
  · exact ha t ht u hu S
  · exact Spin.Transports.zero _ _

lemma colorPiece_supported (hL : 4 ∣ L) (ha : SupportedFamily A)
    (i : Fin (colorCount d)) : SupportedFamily (colorPiece hL A i) := by
  intro S
  unfold colorPiece
  split
  · exact ha S
  · exact ⟨.zero,fun hn => (hn rfl).elim⟩

lemma colorPiece_local (hL : 4 ∣ L) (ha : Local A)
    (i : Fin (colorCount d)) : Local (colorPiece hL A i) := by
  intro S
  unfold colorPiece
  split
  · exact ha S
  · exact ⟨fun hn => (hn rfl).elim,OutsideCommute.zero _,Commute.zero_left _⟩

lemma colorPiece_hermitian (hL : 4 ∣ L) (ha : Hermitian A)
    (i : Fin (colorCount d)) : Hermitian (colorPiece hL A i) := by
  intro S
  unfold colorPiece
  split
  · exact ha S
  · exact LinearMap.IsSymmetric.zero

lemma colorPiece_skew (hL : 4 ∣ L)
    (ha : ∀ S, LinearMap.adjoint (A S) = -(A S))
    (i : Fin (colorCount d)) (S : SetOfSites d L) :
    LinearMap.adjoint (colorPiece hL A i S) = -(colorPiece hL A i S) := by
  unfold colorPiece
  split
  · exact ha S
  · rw [map_zero,neg_zero]

lemma colorPiece_onorm_le (hL : 4 ∣ L) (A : Family d L)
    (i : Fin (colorCount d)) (S : SetOfSites d L) :
    onorm (d := d) (colorPiece hL A i S) ≤ onorm (d := d) (A S) := by
  unfold colorPiece
  split
  · exact le_rfl
  · rw [onorm,map_zero,norm_zero]
    exact onorm_nonneg (d := d) (A S)

/-- Restriction to a color costs nothing in the weighted site norm.
The estimate holds for every real exponent. -/
lemma weight_colorPiece (hL : 4 ∣ L) (κ : ℝ) (A : Family d L)
    (i : Fin (colorCount d)) :
    weight κ (colorPiece hL A i) ≤ weight κ A := by
  refine Finset.sup'_le _ _ fun x _ => le_trans ?_ (weight_at le_rfl x)
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left (colorPiece_onorm_le hL A i S)
      (Real.exp_pos _).le
  · exact le_rfl

/-- Connected supports of at most three sites with the same color
are either equal or disjoint. Each color therefore gives a layer. -/
theorem colorPiece_layer (hL : 4 ∣ L) (ha : SupportedFamily A)
    (hskew : ∀ S, LinearMap.adjoint (A S) = -(A S))
    (hsize : ∀ S, A S ≠ 0 → S.card ≤ 3) (i : Fin (colorCount d)) :
    Layer (colorPiece hL A i) := by
  have hs (S : SetOfSites d L) (hn : A S ≠ 0) :
      Perturbation.Supported (d := d) 3 S :=
    ⟨hsize S hn,(ha S).2 hn⟩
  refine ⟨(colorPiece_supported hL ha i).locality,?_,?_⟩
  · intro S
    exact ⟨colorPiece_skew hL hskew i S,
      fun hn => hsize S (colorPiece_ne_zero_iff.mp hn).2⟩
  · intro S T hn hm hne
    obtain ⟨hc,hS⟩ := colorPiece_ne_zero_iff.mp hn
    obtain ⟨hc',hT⟩ := colorPiece_ne_zero_iff.mp hm
    exact disjoint_of_supportColor_eq hL (hs S hS) (hs T hT)
      (hc.trans hc'.symm) hne

/-- A decomposition into a dimension-dependent number of periodic
layers, with the original weight bound on every layer. -/
theorem color_decomposition (hL : 4 ∣ L) (ha : SupportedFamily A)
    (hskew : ∀ S, LinearMap.adjoint (A S) = -(A S))
    (hp : periodic A) (hsize : ∀ S, A S ≠ 0 → S.card ≤ 3) :
    (∑ i, colorPiece hL A i) = A ∧
    ∀ i : Fin (colorCount d), Layer (colorPiece hL A i) ∧
      SupportedFamily (colorPiece hL A i) ∧ periodic (colorPiece hL A i) ∧
      ∀ κ : ℝ, weight κ (colorPiece hL A i) ≤ weight κ A :=
  ⟨sum_colorPiece hL A,fun i =>
    ⟨colorPiece_layer hL ha hskew hsize i,colorPiece_supported hL ha i,
      colorPiece_periodic hL hp i,fun κ => weight_colorPiece hL κ A i⟩⟩

/-- Exact conjugation by one color preserves polynomial locality.
The support cutoff grows by at most a factor of three, independently
of the order of the commutator series. -/
theorem colorPiece_conjugation {r : ℕ} (hL : 4 ∣ L) (ha : SupportedFamily A)
    (hskew : ∀ S, LinearMap.adjoint (A S) = -(A S))
    (hsize : ∀ S, A S ≠ 0 → S.card ≤ 3) (i : Fin (colorCount d))
    (hb : SupportedFamily B)
    (hr : ∀ S : SetOfSites d L, r < S.card → B S = 0) :
    SupportedFamily (probeImage (colorPiece hL A i) B) ∧
    (∀ S : SetOfSites d L, 3 * r < S.card →
      probeImage (colorPiece hL A i) B S = 0) ∧
    clTotal (probeImage (colorPiece hL A i) B) =
      NormedSpace.exp (clTotal (colorPiece hL A i)) * clTotal B *
        NormedSpace.exp (-clTotal (colorPiece hL A i)) := by
  have hl := colorPiece_layer hL ha hskew hsize i
  obtain ⟨hs,_,he⟩ := layer_conjugation_support hl
    (colorPiece_supported hL ha i) hb hr
  exact ⟨hs,probeImage_layer_zero hl hr,he⟩

/-- Enumerate the colors in the natural-number indexing used by
`gates`, extending the sequence by zero beyond the palette. -/
def colorLayers (hL : 4 ∣ L) (A : Family d L) (j : ℕ) : Family d L :=
  if hj : j < colorCount d then colorPiece hL A ⟨j,hj⟩ else 0

lemma colorLayers_fin (hL : 4 ∣ L) (A : Family d L) (i : Fin (colorCount d)) :
    colorLayers hL A i.val = colorPiece hL A i := by
  rw [colorLayers,dite_eq_left i.isLt]

lemma sum_colorLayers (hL : 4 ∣ L) (A : Family d L) :
    (∑ j ∈ Finset.range (colorCount d), colorLayers hL A j) = A := by
  rw [← Fin.sum_univ_eq_sum_range (colorLayers hL A)]
  refine Eq.trans ?_ (sum_colorPiece hL A)
  exact Finset.sum_congr rfl fun i _ => colorLayers_fin hL A i

/-- The ordered product of the color gates preserves electron sectors
and commutes with four-shifts. The last gate index is inclusive. -/
theorem color_gates (hL : 4 ∣ L) (ha : SupportedFamily A)
    (hskew : ∀ S, LinearMap.adjoint (A S) = -(A S))
    (hp : periodic A) (hsize : ∀ S, A S ≠ 0 → S.card ≤ 3) :
    let F := colorLayers hL A
    let n := colorCount d - 1
    n+1 = colorCount d ∧
    (∑ j ∈ Finset.range (n+1), F j) = A ∧
    ∃ hl : ∀ j ≤ n, Layer (F j),
      (∀ j ≤ n, SupportedFamily (F j)) ∧ (∀ j ≤ n, periodic (F j)) ∧
      (∀ j ≤ n, ∀ κ : ℝ, weight κ (F j) ≤ weight κ A) ∧
      (∀ k, ∀ ψ : Vec d L, gates hl ψ ∈ electronSector (V d L × Fin 2) k ↔
        ψ ∈ electronSector (V d L × Fin 2) k) ∧
      ∀ (t : V d L), fourShift (d := d) t → ∀ u, Spin.shiftSigns (d := d) t u →
        ∀ ψ, gates hl (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
          Spin.pull (Spin.shiftO (d := d) t) u (gates hl ψ) := by
  intro F n
  have hn : n+1 = colorCount d := Nat.sub_add_cancel (colorCount_pos d)
  have hparts := (color_decomposition hL ha hskew hp hsize).2
  have h (j : ℕ) (hj : j ≤ n) :
      Layer (F j) ∧ SupportedFamily (F j) ∧ periodic (F j) ∧
        ∀ κ : ℝ, weight κ (F j) ≤ weight κ A := by
    have hj' : j < colorCount d := by
      rw [← hn]
      exact Nat.lt_succ_of_le hj
    have he : F j = colorPiece hL A ⟨j,hj'⟩ := colorLayers_fin hL A ⟨j,hj'⟩
    rw [he]
    exact hparts _
  have hl : ∀ j ≤ n, Layer (F j) := fun j hj => (h j hj).1
  have hs : ∀ j ≤ n, SupportedFamily (F j) := fun j hj => (h j hj).2.1
  have ht : ∀ j ≤ n, periodic (F j) := fun j hj => (h j hj).2.2.1
  refine ⟨hn,?_,hl,hs,ht,fun j hj => (h j hj).2.2.2,
    gates_preserve hl hs,gates_shift hl ht⟩
  rw [hn]
  exact sum_colorLayers hL A

/-- The inverse of the doublon commutator acts separately on each
support, so it commutes with restriction to a color. -/
lemma colorPiece_generator (hL : 4 ∣ L) (U : ℝ) (B : Family d L)
    (i : Fin (colorCount d)) :
    colorPiece hL (generator U B) i = generator U (colorPiece hL B i) := by
  funext S
  by_cases h : supportColor (d := d) hL S = i <;>
    simp [colorPiece,h,generator,inverseD_zero]

lemma colorPiece_high (hL : 4 ∣ L) (B : Family d L) (i : Fin (colorCount d)) :
    colorPiece hL (high B) i = high (colorPiece hL B i) := by
  funext S
  by_cases h : supportColor (d := d) hL S = i <;>
    simp [colorPiece,h,high,BeforeCut.diag_apply,pinchDoublons]

lemma generator_periodic (U : ℝ) (hb : periodic B) :
    periodic (generator U B) := by
  intro t ht u hu S
  unfold generator
  exact (transport_inverseD (S := S) (hb t ht u hu S)).smul _

/-- The commutator of a color generator with the penalty cancels
precisely the high part carried by that color. -/
theorem colorPiece_generator_term (hL : 4 ∣ L) (hu : 0 < U) (hb : Local B)
    (i : Fin (colorCount d)) (S : SetOfSites d L) :
    colorPiece hL (generator U B) i S * ((U:ℂ) • D d L) -
      ((U:ℂ) • D d L) * colorPiece hL (generator U B) i S =
        -(colorPiece hL (high B) i S) := by
  rw [colorPiece_generator,colorPiece_high]
  exact generator_term hu (colorPiece_local hL hb i) S

theorem colorPiece_generator_cancel (hL : 4 ∣ L) (hu : 0 < U)
    (hb : Local B) (ha : A = generator U B) (i : Fin (colorCount d)) :
    colorPiece hL A i = generator U (colorPiece hL B i) ∧
    ∀ S, colorPiece hL A i S * ((U:ℂ) • D d L) -
      ((U:ℂ) • D d L) * colorPiece hL A i S =
        -(colorPiece hL (high B) i S) := by
  subst A
  exact ⟨colorPiece_generator hL U B i,colorPiece_generator_term hL hu hb i⟩

lemma colorPiece_generator_ad (hL : 4 ∣ L) (hu : 0 < U) (hb : Local B)
    (i : Fin (colorCount d)) :
    AdSeries.ad (clTotal (colorPiece hL (generator U B) i)) (BeforeCut.penalty d L U) =
      -clTotal (colorPiece hL (high B) i) := by
  rw [colorPiece_generator,colorPiece_high]
  exact generator_ad hu (colorPiece_local hL hb i)

/-- Summing the linear commutator contributions of the layers
recovers the full high-part cancellation. -/
theorem sum_colorPiece_generator_ad (hL : 4 ∣ L) (hu : 0 < U) (hb : Local B) :
    (∑ i, AdSeries.ad (clTotal (colorPiece hL (generator U B) i))
      (BeforeCut.penalty d L U)) = -clTotal (high B) := by
  simp_rw [colorPiece_generator_ad hL hu hb]
  rw [Finset.sum_neg_distrib,sum_clTotal_colorPiece]

/-- A short periodic Hermitian interaction supplies a full round of
supported skew layers. Each generator satisfies the inverse-gap bound
in terms of the original high part. -/
theorem generator_color_decomposition (hL : 4 ∣ L) (hu : 0 < U)
    (hb : SupportedFamily B) (hh : Hermitian B) (hp : periodic B)
    (hsize : ∀ S, B S ≠ 0 → S.card ≤ 3) :
    (∑ i, generator U (colorPiece hL B i)) = generator U B ∧
    ∀ i : Fin (colorCount d), Layer (generator U (colorPiece hL B i)) ∧
      SupportedFamily (generator U (colorPiece hL B i)) ∧
      periodic (generator U (colorPiece hL B i)) ∧
      ∀ κ : ℝ, weight κ (generator U (colorPiece hL B i)) ≤
        2/U * weight κ (high B) := by
  have hs (S : SetOfSites d L) (hn : generator U B S ≠ 0) : S.card ≤ 3 :=
    hsize S fun hz => hn (by simp [generator,hz,inverseD_zero])
  obtain ⟨hsum,hparts⟩ := color_decomposition hL (hb.generate U)
    (generator_skew (U := U) hh) (generator_periodic U hp) hs
  constructor
  · simp_rw [← colorPiece_generator]
    exact hsum
  · intro i
    rw [← colorPiece_generator]
    obtain ⟨hl,ha,ht,hw⟩ := hparts i
    exact ⟨hl,ha,ht,fun κ => (hw κ).trans (generator_weight B hu κ)⟩

end Circuit

end FromZero
