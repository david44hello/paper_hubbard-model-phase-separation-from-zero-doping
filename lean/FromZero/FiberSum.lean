-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ExtensionRate
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Config A} {C : ℝ}

theorem partition_from_fibers (W : Weights A) (t : Bool) {F : Pairs A → Pairs A}
    (hs : (matchings Y).image F = matchings X)
    (h : ∀ π ∈ matchings X,
      (∑ τ ∈ matchings Y, if F τ = π then weight W Y t τ else 0) ≤ C*weight W X t π) :
    partition W Y t ≤ C * partition W X t := by
  have he := Finset.sum_le_sum h
  rw [Finset.sum_comm,← Finset.mul_sum] at he
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl fun τ ht => ?_
  have hf : F τ ∈ matchings X := hs ▸ Finset.mem_image_of_mem F ht
  simp [hf]

variable {d : Dim} {L : ℕ} [NeZero L] {r : ℕ} {s : Seeds (V d L)}

theorem partition_from_extension {X B : Config (V d L)} (hs : s.bounded)
    (hb : addition (distance (d := d)) r X B)
    (t : Bool) :
    extensionRate d r * partition (law (d := d) s) X t ≤
      partition (law (d := d) s) (X ∪ B) t := by
  let W := law (d := d) s
  have hw := kernel_pos (n := d.toNat) (dist := distance (d := d) (L := L))
    (fun _ _ => Real.sqrt_nonneg _)
  obtain ⟨β,hβ⟩ := exists_matching (X := B) hb.2.2.1.symm.le
  have hv : Valid B β := (Finset.mem_filter.mp hβ).2
  have hsub : B ⊆ X ∪ B := Finset.subset_union_right
  have hsum := sum_matching_extensions hsub hb.2.2.1 hv (weight W (X ∪ B) t)
  have he : (X ∪ B) \ B = X := Finset.union_sdiff_cancel_right hb.1
  have hp : 0 ≤ partition W X t :=
    Finset.sum_nonneg fun π _ => (weight_pos W hw hs X t π).le
  refine (mul_le_mul_of_nonneg_right (extension_weight hs hb hv t) hp).trans ?_
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun τ => β ⊆ τ) (matchings (X ∪ B)))
    (fun τ _ _ => (weight_pos W hw hs _ t τ).le))
  rw [hsum]
  change weight W B t β * partition W X t ≤ _
  conv_lhs => rw [← he,partition,Finset.mul_sum]
  refine Finset.sum_le_sum fun π hπ => ?_
  exact (weight_matching_extension W hsub hv (Finset.mem_filter.mp hπ).2 t).symm.le

end FromZero.Match
