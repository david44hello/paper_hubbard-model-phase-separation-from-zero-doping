-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FringeRead
public import FromZero.PairedCount
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}


open WeakExchange.Absorb Whitney
variable {T : SetOfSites d L} {r : ℕ} {a : V d L}

lemma sharp_marks (G : Layout d L) (X : Occupation d L) (hT : T ⊆ corners d L G.q) :
    (∑ x ∈ T.biUnion (cube G.q), realProb d X x) ≤
    (2:ℝ)^d.toNat * ∑ z ∈ T, n G X 0 z := by
  rw [← localSum_total,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (T.biUnion (cube G.q)))
    (fun x _ _ => mul_nonneg (by positivity : 0 ≤ (2:ℝ)^d.toNat)
      (localSum_nonneg G x T)))
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hx
  have hp := realProb_nonneg (d := d) (X := X) x
  have he := (mul_le_mul_of_nonneg_right (G.grid.onCube z (hT hz) x hxz) hp).trans
    (Finset.single_le_sum (f := fun a => G.grid.χ a x ^ 2 * realProb d X x)
      (fun _ _ => mul_nonneg (sq_nonneg _) hp) hz)
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^d.toNat)] at he
  exact he

lemma near_full_price (hu : 0 < U) (hg : standard G U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (ht : t ∈ leaves G) (hX : amp G U b c t X ≠ 0)
    (hT : T ⊆ F G t ∩ thick G (N G t) (G.M+4)) :
    ∑ x ∈ T.biUnion (cube G.q), realProb d X x ≤
      (2:ℝ)^d.toNat * T.card * (3 * (rhoStarConst d * G.scale U 0 ^ d.toNat)) := by
  have hc : T ⊆ G.centers 0 := hT.trans (Finset.inter_subset_left.trans Finset.sdiff_subset)
  refine (sharp_marks G X (T := T) (by rwa [← base_corners])).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨hf,hz⟩ := Finset.mem_inter.mp (hT ha)
  have hr := near_read hu hg ht hz
  exact full_count G hu hb hX (Nat.zero_le _) (hc ha)
    (all_full G hu hb ht hX (Nat.zero_le _) (hc ha) hr
      (by rw [base_zero]; exact Finset.singleton_subset_iff.mpr hf))

end FromZero.Leaf
