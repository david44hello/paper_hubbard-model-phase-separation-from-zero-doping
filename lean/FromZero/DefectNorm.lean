-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Circuit
public import ExactHubbard.Assembly
public import FromZero.FiniteColors
public import FixedU.Incident
public import WeakExchange.Neighbors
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

/-- A volume-independent bound on the number of connected supports
of at most three sites containing a prescribed site. -/
def shortSupportCap (d : Dim) : ℕ := 2 ^ ((7 : ℕ) ^ d.toNat)

def shortSupportsAt (x : V d L) : Finset (SetOfSites d L) :=
  Finset.univ.filter fun S : SetOfSites d L =>
    x ∈ S ∧ Perturbation.Supported (d := d) 3 S

lemma mem_shortSupportsAt {x : V d L} {S : SetOfSites d L} :
    S ∈ shortSupportsAt (d := d) x ↔
      x ∈ S ∧ Perturbation.Supported (d := d) 3 S := by
  simp only [shortSupportsAt,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The unit grid contains every torus site. The path diameter bound
therefore places an entire short support in one periodic neighborhood,
including on tori whose side is smaller than the neighborhood width. -/
lemma short_support_subset_neighborhood {S : SetOfSites d L}
    (hs : Perturbation.Supported (d := d) 3 S)
    {x : V d L} (hx : x ∈ S) :
    S ⊆ neighborhood d 1 3 x := by
  have hc (z : V d L) : z ∈ corners d L 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => one_dvd _⟩
  intro y hy
  have hd : torusMaxDist y x ≤ 3 * 1 := (short_support_dist hs hy hx).le
  obtain ⟨k,hk,he⟩ := near_offset (d := d) (q := 1) (r := 3)
    zero_lt_one (one_dvd L) (hc y) (hc x) hd
  exact Finset.mem_image.mpr ⟨k,Fintype.mem_piFinset.mpr
    (fun i => Finset.mem_Icc.mpr (hk i)),he.symm⟩

/-- Inclusion into the powerset of the radius-three neighborhood
bounds the number of possible supports independently of the side. -/
theorem shortSupportsAt_card (x : V d L) :
    (shortSupportsAt (d := d) x).card ≤ shortSupportCap d := by
  have hsub : shortSupportsAt (d := d) x ⊆
      (neighborhood d 1 3 x).powerset := by
    intro S hS
    obtain ⟨hx,hs⟩ := mem_shortSupportsAt.mp hS
    exact Finset.mem_powerset.mpr (short_support_subset_neighborhood hs hx)
  have hn : (neighborhood d 1 3 x).card ≤ 7 ^ d.toNat :=
    neighborhood_card (d := d) (q := 1) (r := 3) x
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_powerset,shortSupportCap]
  exact pow_le_pow_right₀ (by norm_num) hn

/-- A uniform bound on each short connected term gives a uniform
bound on the unweighted site norm of the family. -/
lemma short_weight_le {A : Family d L} {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ S, A S ≠ 0 → Perturbation.Supported (d := d) 3 S)
    (ha : ∀ S, onorm (d := d) (A S) ≤ B) :
    weight 0 A ≤ (shortSupportCap d : ℝ) * B := by
  refine Finset.sup'_le _ _ fun x _ => ?_
  simp only [zero_mul,Real.exp_zero,one_mul]
  let T := shortSupportsAt (d := d) x
  have hc : (T.card : ℝ) ≤ shortSupportCap d :=
    Nat.cast_le.mpr (shortSupportsAt_card (d := d) x)
  calc
    _ ≤ ∑ S : SetOfSites d L, if S ∈ T then B else 0 := by
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases ht : S ∈ T
      · have hx : x ∈ S := (mem_shortSupportsAt.mp ht).1
        rw [ite_eq_left hx,ite_eq_left ht]
        exact ha S
      rw [ite_eq_right ht]
      split
      · rename_i hx
        have hz : A S = 0 := by
          by_contra hn
          exact ht (mem_shortSupportsAt.mpr ⟨hx,hs S hn⟩)
        simp [hz,onorm]
      · exact le_rfl
    _ = (T.card : ℝ) * B := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hb

/-- The entire perturbation has an extensive operator norm bound
with its exchange factor retained. Locality removes the empty support.
The estimate uses no upper bound on the range of the tail. -/
theorem potential_total_onorm {Z : Potential d L} {U C₀ ε : ℝ} {s₀ : ℕ}
    (hz : Z.good U C₀ ε s₀) (hu : 0 < U) (hc : 0 ≤ C₀) :
    onorm (d := d) (total (Z.short + Z.tail)) ≤
      ((shortSupportCap d : ℝ) * C₀ + ε) * exchangeJ U * torusSites d L := by
  obtain ⟨hl,_,_,ht,_,_,hs,_,he⟩ := hz
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hw : weight 0 Z.short ≤
      (shortSupportCap d : ℝ) * (C₀ * exchangeJ U) := by
    refine short_weight_le (mul_nonneg hc hj.le) ?_ (fun S => (hs S).2.1)
    intro S hn
    exact ⟨le_of_not_gt (fun h => hn ((hs S).1 h)),(hl S).1 hn⟩
  have hr : weight 0 Z.tail ≤ ε * exchangeJ U := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    simp only [zero_mul,Real.exp_zero,one_mul]
    exact he x
  have h0 : (Z.short + Z.tail) ∅ = 0 := by
    rw [Pi.add_apply,Local.zero hl,Local.zero ht,add_zero]
  have hsum := (weight_add 0 Z.short Z.tail).trans (add_le_add hw hr)
  exact (total_onorm h0 hsum le_rfl).trans_eq (by ring)

/-- Sum a uniformly bounded operator over ordered nearest-neighbor
pairs. The degree upper bound holds even when opposite coordinate
directions coincide on the torus. -/
lemma adjacent_sum_onorm (A : V d L → V d L → Op d L) {B : ℝ}
    (hb : 0 ≤ B) (ha : ∀ x y, onorm (d := d) (A x y) ≤ B) :
    onorm (d := d) (∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y then A x y else 0) ≤
      2 * (d.toNat : ℝ) * B * torusSites d L := by
  have hn : Fintype.card (V d L) = torusSites d L := by
    simp [V,Site,torusSites]
  have hrow (x : V d L) :
      onorm (d := d) (∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then A x y else 0) ≤
        2 * (d.toNat : ℝ) * B := by
    rw [← Finset.sum_filter]
    refine (sum_bound _ _ (C := B) fun y _ => ha x y).trans ?_
    apply mul_le_mul_of_nonneg_right _ hb
    exact_mod_cast torus_degLe d.toNat L x
  refine (sum_bound _ _ (C := 2 * (d.toNat : ℝ) * B)
    fun x _ => hrow x).trans_eq ?_
  rw [Finset.card_univ,hn,mul_comm]

/-- Each ordered bond contributes at most four from the
doublon-preserving hopping and thirteen from the singlet term.
The factor one half converts the ordered sum to the bond sum. -/
lemma core_total_onorm {U : ℝ} (hu : 4 ≤ U) :
    onorm (d := d) (total (Pair.core d L U)) ≤
      17 * (d.toNat : ℝ) * torusSites d L := by
  have hp : 0 < U := by linarith
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hp
  have hj1 : exchangeJ U ≤ 1 := (div_le_one hp).mpr hu
  let A (x y : V d L) : Op d L :=
    bondHopD (d := d) x y - (exchangeJ U : ℂ) • singletOp x y
  have ha (x y : V d L) : onorm (d := d) (A x y) ≤ 17 := by
    unfold A onorm
    rw [map_sub,map_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hj]
    exact (add_le_add (onorm_bondHopD_le (d := d) x y)
      (mul_le_mul hj1 (Pair.singlet_size (d := d) x y)
        (onorm_nonneg _) zero_le_one)).trans_eq (by norm_num)
  have h := adjacent_sum_onorm (d := d) A (by norm_num : (0 : ℝ) ≤ 17) ha
  rw [Assemble.core_total]
  unfold onorm
  rw [map_smul,norm_smul,show ‖((1:ℂ)/2)‖ = (1:ℝ)/2 by norm_num]
  exact (mul_le_mul_of_nonneg_left h
    (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq (by ring)

/-- For the raw Hubbard Hamiltonian the interaction cancels exactly.
Each directed hopping term is a sum of two contractions, one for
each spin. This estimate holds for every real repulsion. -/
theorem hubbardModelOp_sub_D_onorm (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    onorm (d := d) (hubbardModelOp (torusGraph d.toNat L) U -
      (U : ℂ) • D d L) ≤ 4 * (d.toNat : ℝ) * torusSites d L := by
  let A (x y : V d L) : Op d L :=
    ∑ σ : Fin 2, create (x,σ) * annihilate (y,σ)
  have ha (x y : V d L) : onorm (d := d) (A x y) ≤ 2 := by
    have hσ (σ : Fin 2) :
        onorm (d := d) (create (x,σ) * annihilate (y,σ)) ≤ 1 :=
      (prod_bound (onorm_create_le (d := d) (x,σ))
        (onorm_annihilate_le (d := d) (y,σ))).trans_eq (by norm_num)
    unfold A
    exact (sum_bound _ _ fun σ _ => hσ σ).trans_eq (by norm_num)
  have h := adjacent_sum_onorm (d := d) A (by norm_num : (0 : ℝ) ≤ 2) ha
  rw [hubbardModelOp,D,add_sub_cancel_right,hoppingOp]
  unfold onorm
  rw [map_neg,norm_neg]
  exact h.trans_eq (by ring)

/-- A common extensive norm constant for the two Hamiltonians.
It depends only on the dimension and the short-term coefficient. -/
def defectNormCap (d : Dim) (C₀ : ℝ) : ℝ :=
  (shortSupportCap d : ℝ) * C₀ + 1 + 17 * (d.toNat : ℝ)

lemma defectNormCap_pos (d : Dim) {C₀ : ℝ} (hc : 0 < C₀) :
    0 < defectNormCap d C₀ := by
  unfold defectNormCap
  positivity

/-- The crude operator norm estimate of Section 8.1 for a good
potential, uniformly in the side, tail range and repulsion. -/
theorem potential_sub_D_onorm {Z : Potential d L} {U C₀ ε : ℝ} {s₀ : ℕ}
    (hz : Z.good U C₀ ε s₀) (hu : 4 ≤ U) (hc : 0 < C₀)
    (he : ε ∈ Set.Icc (0 : ℝ) 1) :
    onorm (d := d) (Z.ham U - (U : ℂ) • D d L) ≤
      defectNormCap d C₀ * torusSites d L := by
  have hp : 0 < U := by linarith
  have hj : exchangeJ U ≤ 1 := (div_le_one hp).mpr hu
  have ht := potential_total_onorm hz hp hc.le
  have hcoeff : ((shortSupportCap d : ℝ) * C₀ + ε) * exchangeJ U ≤
      (shortSupportCap d : ℝ) * C₀ + 1 :=
    (mul_le_of_le_one_right
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hc.le) he.1) hj).trans
        (add_le_add le_rfl he.2)
  have hrest := ht.trans (mul_le_mul_of_nonneg_right hcoeff
    (Nat.cast_nonneg (torusSites d L)))
  have hcore := core_total_onorm (d := d) (L := L) hu
  rw [Potential.ham,← Assemble.core_total,add_assoc,add_sub_cancel_left]
  refine (onorm_add_le _ _).trans ((add_le_add hrest hcore).trans_eq ?_)
  unfold defectNormCap
  exact (add_mul _ _ _).symm

/-- Choose one positive constant before the side, repulsion and
potential. Both bounds concern operators on the entire Fock space
and require no restriction to an electron-number sector. -/
theorem defect_norm_bounds (d : Dim) {C₀ : ℝ} (hc : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ L : ℕ, ∀ [NeZero L], ∀ U : ℝ,
        onorm (d := d) (hubbardModelOp (torusGraph d.toNat L) U -
          (U : ℂ) • D d L) ≤ K * torusSites d L ∧
        (4 ≤ U → ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ s₀ : ℕ,
          ∀ Z : Potential d L, Z.good U C₀ ε s₀ →
            onorm (d := d) (Z.ham U - (U : ℂ) • D d L) ≤
              K * torusSites d L) := by
  refine ⟨defectNormCap d C₀,defectNormCap_pos d hc,?_⟩
  intro L inst U
  constructor
  · have hk : 4 * (d.toNat : ℝ) ≤ defectNormCap d C₀ := by
      have hn : 0 ≤ (shortSupportCap d : ℝ) * C₀ := by positivity
      unfold defectNormCap
      linarith only [hn,Nat.cast_nonneg (α := ℝ) d.toNat]
    exact (hubbardModelOp_sub_D_onorm d L U).trans
      (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  · intro hu ε he s₀ Z hz
    exact potential_sub_D_onorm hz hu hc he

end Circuit

end FromZero
