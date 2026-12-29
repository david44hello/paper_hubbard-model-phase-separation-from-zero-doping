-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PhysicalBill
public import FromZero.ExtraTotal
public import FromZero.SpatialProof
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match
namespace Clean

theorem site_law (d : Dim) : SiteLaw d := by
  intro r hr C₁ hc
  obtain ⟨C,hC,hl⟩ := change_law d r hr C₁ hc
  obtain ⟨K,hK,hm⟩ := transfers d r hc
  obtain ⟨J,hJ,hi⟩ := insertion d r hr C₁ hc
  obtain ⟨M,hM,hloc⟩ := local_law d r hr C₁ hc
  let D := 2 * routeFactor K C r
  have hd : 0 < D := routeFactor_pos hK hC r
  let A := 2 + 8*D*52
  let G := 8*D*(240 + 81*J + 240*M^2*J)
  have hA : 0 < A := by unfold A; positivity
  have hG : 0 < G := by unfold G; positivity
  refine ⟨4^r*(A+G)+2,by positivity,?_⟩
  intro L inst _ s κ hs X ha
  let W := law (d := d) s
  let T := defects (d := d) X
  have hw : ∀ x y, 0 < W.w x y := kernel_w s
  have hn := initial_nonneg (d := d) hs.1 ha
  have hp : 0 ≤ stopped W T := stopped_nonneg hw hs.1 ha
  have hx : 0 ≤ baseBudget W κ T :=
    add_nonneg hp (mul_nonneg (sq_nonneg _) (count_single_nonneg hw hs.1 T))
  have hy : 0 ≤ extraBudget W T := add_nonneg (add_nonneg hp hn.1) hn.2.2
  refine site_of_pair hs.1 ha (fixedBill_nonneg hw hs.1 ha hd.le κ)
    (extraBill_nonneg hw hs.1 ha hd.le (distance (d := d)) r) ?_ ?_
    (physical_pair hs.1 hC (hl L s κ hs) hK (hm L s κ hs) ha)
  · exact (fixed_total hw hs.1 ha hd.le κ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG.le) hx)
  have ht := extra_total hw hs.1 ha hJ hM (hloc L s κ hs) (hi L s κ hs T ha)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hy)
  unfold extraBill G
  rw [← Finset.mul_sum,mul_assoc (8*D)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Clean

/-- Proposition 4.1 with the same seed assumptions and the same
separation of the short and tail terms as in the statement. -/
theorem cleaning_law : proposition_4_1 :=
  fun d => Clean.cleaning_of_site (Clean.site_law d)

/-- The energy and spatial results need only the joint energy
estimates on the prescribed grid for the chosen circuit. -/
theorem main_of_fixed_estimates (h : ∀ d, Estimates d (setupFor d)) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 :=
  fixed_main cleaning_law h

end FromZero
