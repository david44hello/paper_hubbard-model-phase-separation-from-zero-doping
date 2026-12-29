-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SpliceBound
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {r : ℕ} {L : ℕ} [NeZero L] {s : Seeds (V d L)}
    {X B : Config (V d L)} {K C : ℝ}

theorem local_of_contracts (hs : s.bounded) (ha : allowed X) (hk : 1 ≤ K)
    (hm : moveConst d r ≤ C) (hk' : K ≤ C) (hc : K / extensionRate d r ≤ C)
    (hf : ∀ B, addition (distance (d := d)) r X B →
      Contracts (law (d := d) s) X B (holes B) K) :
    LocalBound (law (d := d) s) (distance (d := d)) r C X := by
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  have hw₀ := fun x y => (hw x y).le
  have hc₀ := (moveConst_pos d r).trans_le hm
  have hk₀ := zero_lt_one.trans_le hk
  have he := (div_le_iff₀ (extensionRate_pos d r)).mp hc
  refine ⟨move_bound_law_of_le hm hs X,fun B hb => ?_⟩
  obtain ⟨F,himage,hkeep,hf⟩ := hf B hb
  have hsum (t : Bool) (π : Pairs (V d L)) (hπ : π ∈ matchings X) :
      (∑ τ ∈ matchings (X ∪ B), if F τ = π then weight W (X ∪ B) t τ else 0) ≤
        K * weight W X t π := by
    rw [← Finset.sum_filter]
    exact (hf t π hπ).1
  constructor
  · refine ⟨F,himage,hkeep,fun t π hπ => ?_⟩
    have hp := (weight_pos W hw hs X t π).le
    refine ⟨(hsum t π hπ).trans (mul_le_mul_of_nonneg_right hk' hp),fun u hu z hz => ?_⟩
    have hh := (hf t π hπ).2 u hu z hz
    simp only [fiber,Finset.sum_filter,ite_and] at hh ⊢
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk'
      (penalty_nonneg hw₀ _ _ _ _)) hp)
  intro t
  have hpart := partition_from_fibers W t himage (hsum t)
  have hpos := (positive_law (d := d) hs ha t).le
  refine ⟨⟨?_,hpart.trans (mul_le_mul_of_nonneg_right hk' hpos)⟩,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (partition_from_extension hs hb t) hc₀.le)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hpos (hk.trans he)
  intro β hβ
  have hv : Valid B β := (Finset.mem_filter.mp hβ).2
  constructor
  · refine le_trans ?_ (probability_floor hs ha hb hv t hk₀ hpart)
    rw [div_le_div_iff₀ hc₀ hk₀,one_mul,mul_comm (extensionRate d r)]
    exact he
  exact conditioned_extension W hw hs ha hb.1 hb.2.2.1 hv t

theorem local_from_single (d : Dim)
    (h : ∀ r : ℕ, 3 ≤ r → ∃ K : ℝ, 1 ≤ K ∧
      ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), s.bounded →
        ∀ X B, addition (distance (d := d)) r X B →
          SingleStep (law (d := d) s) B (holes B) K) :
    LocalLaw d := by
  intro r hr _ _
  obtain ⟨K,hk,hstep⟩ := h r hr
  let J := (2*K)^r
  have hk' : 1 ≤ 2*K := by linarith
  have hj : 1 ≤ J := one_le_pow₀ hk'
  let C := max (moveConst d r) (max J (J / extensionRate d r))
  refine ⟨C,(moveConst_pos d r).trans_le (le_max_left _ _),?_⟩
  intro L inst s _ hs X ha
  apply local_of_contracts hs.1 ha hj (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  intro B hb
  have hw : ∀ x y, 0 ≤ (law (d := d) s).w x y :=
    fun x y => (kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg x y).le
  exact contracts_mono hw hs.1
    (contracts_induction hw hs.1 hk (hstep L s hs.1 X B hb) hb.1 hb.2.2.1)
    (pow_le_pow_right₀ hk' hb.2.2.2.1)

end FromZero.Match
