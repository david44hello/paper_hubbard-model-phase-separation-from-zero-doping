-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalProof
public import FromZero.LocalVariation
public import FromZero.CountScaling
public import FromZero.MoveDensity
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

theorem bare_good (d : Dim) (L r : ℕ) [NeZero L] :
    (bare (d := d) (L := L)).seed.good d.toNat r (distance (d := d)) 1 0 := by
  simp [Seeds.good,Seeds.base,Seeds.bounded,bare,law]

/-- Both parts of Lemma 4.3. In fact the inequalities hold without
using the range of the test function. -/
theorem change_of_count : FromZero.lemma_4_3 := by
  intro d r hr
  obtain ⟨C,hC,hlocal⟩ := local_law d r hr 1 zero_lt_one
  let M := moveConst d r
  let K := max (C^2 * (2*r)) (max (2*M^2) (2*M^4))
  have hm : 0 < M := moveConst_pos d r
  have hk : 2*M^2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk' : 2*M^4 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,lt_of_lt_of_le (by positivity) hk,?_⟩
  intro L inst X ha g _
  let W := bare (d := d) (L := L)
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  have hs := (bare_good d L r).1
  constructor
  · intro u z hmove
    obtain ⟨t,ht,hl,hp,he⟩ := move_density ha hmove g
    refine move_count_bound hw hs ha u z hk hk' g t hp he ?_
    have hdep : DependsOn X {u} t :=
      fun π τ hπ hτ hi => hl π τ hπ hτ (hi u (Finset.mem_singleton_self _))
    simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using
      local_variation hw hs ha (Finset.singleton_subset_iff.mpr hmove.1) g ht hdep
  intro B hb
  obtain ⟨β,hβ⟩ := exists_matching (X := B) hb.2.2.1.symm.le
  have hv : Valid B β := (Finset.mem_filter.mp hβ).2
  have hp := (((hlocal L W.seed 0 (bare_good d L r) X ha).2 B hb).2 false).2 β hβ
  refine add_count_bound hw hs ha hb hv hC (le_max_left _ _) hp.1 g ?_
  have ht : ∀ π, Valid (X ∪ B) π → ind (β ⊆ π) ∈ Set.Icc (0:ℝ) 1 := by
    intro π _
    unfold ind
    split <;> simp
  simpa only [one_pow,one_mul] using
    local_variation hw hs (allowed_union ha hb.1 hb.2.2.1) Finset.subset_union_right
      g ht (depends_on_matching _ hv)

end FromZero.Match
