-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FullGain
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

open WeakExchange.Absorb Whitney HubbardCoexistence.Phys
variable {I : SetOfSites d L} {r : ℕ} {y : V d L}

variable {S δ : ℝ} {M : ℕ}

/-- Both error coefficients in the change of slope go to zero with
the repulsion, at fixed width and fixed maximal radius. -/
theorem gain_choice (d : Dim) (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (M : ℕ)
    (hS : 1 ≤ S) (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ m : ℝ, supportAt d U b m →
      ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, rangeOf G M G.k U S →
      pressure d U b m * volumeFee G U ≤ δ ∧
      (m-mZero d U) * crossFactor d ≤ δ * (polaronR d U ^ 2 * U) := by
  let V := ((2*M+1:ℕ):ℝ)^d.toNat * (S+1)^d.toNat
  have hS' := zero_lt_one.trans_le hS
  have hV : 0 < V := by unfold V; positivity
  have hρ := Sec1.rhoStarConst_pos d
  have hC := crossFactor_pos d
  let η := min (δ / (rhoStarConst d * V)) (δ / crossFactor d)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [support_small d hb hη,radius_large d,eventually_ge_atTop (1:ℝ)]
    with U h hr hu
  intro m hm L inst G hg
  obtain ⟨hs,hp⟩ := h m hm
  have ht := unit_volume_pos G (zero_lt_one.trans_le hu) 0
  have hfee : volumeFee G U ≤ V := by
    unfold volumeFee V
    rw [hg.2.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hg.2.2.2.2 _) (by positivity)
  constructor
  · refine (mul_le_mul_of_nonneg_left hfee hp.1).trans ?_
    refine (mul_le_mul_of_nonneg_right hp.2 hV.le).trans ?_
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hρ hV)).mp (min_le_left _ _)
  exact ((le_div_iff₀ hC).mp (hs.2.trans (min_le_right _ _))).trans
    (le_mul_of_one_le_right hδ.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) hu))

end FromZero.Leaf
