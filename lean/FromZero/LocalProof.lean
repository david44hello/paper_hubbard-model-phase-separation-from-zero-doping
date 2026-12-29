-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalAssembly
public import FromZero.SpliceMap
public import FromZero.SpliceWeight
public import FromZero.KernelMass
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

set_option maxHeartbeats 600000 in
/-- Lemma 3.1, including the estimate for a specified old defect and
uniformity for all the possible reference holes in the same addition. -/
theorem local_law : FromZero.lemma_3_1 := by
  intro d
  obtain ⟨M,hM,hmass⟩ := kernel_mass d
  apply local_from_single
  intro r _
  obtain ⟨K,hk,hweight⟩ := splice_weight d r
  refine ⟨K*(1+(M+M)),one_le_mul_of_one_le_of_one_le hk (by linarith only [hM]),?_⟩
  intro L inst s hs X B hB a b ha hb Y hya hyb
  let W := law (d := d) s
  have hw : ∀ x y, 0 ≤ W.w x y :=
    fun x y => (kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg x y).le
  have hw₁ : W.w a b ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (distance_nonneg (d := d) a b)))
  refine contracts_splice (W := W) (X := Y) (T := holes B) (a := a) (b := b) hw hs hw₁ hya hyb hB.2.1 hk (add_nonneg hM.le hM.le) ?_
    (splice_map Y a b hya hyb) ?_
  · intro z _
    have he : (∑ x, W.w x z) = ∑ x, W.w z x :=
      Finset.sum_congr rfl fun x _ => kernel_symm (n := d.toNat) (dist := distance (d := d)) distance_comm x z
    rw [he]
    exact add_le_add (hmass L z) (hmass L z)
  intro z hz
  have hz' : (false,z) ∈ B := (Finset.mem_filter.mp hz).2
  have hd := hB.2.2.2.2
  exact hweight L s hs Y a b z hya hyb (hd (false,a) ha (false,z) hz') (hd (true,b) hb (false,z) hz')

end FromZero.Match
