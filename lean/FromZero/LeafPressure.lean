-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.CriticalEnergy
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

variable {m y : ℝ}

def pressure (d : Dim) (U b m : ℝ) := m * upper d b - scaled d U (upper d b)

lemma tangent_scaled (hu : 0 < U)
    (hi : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (hy : y ∈ Set.Icc (0:ℝ) (polaronR d U ^ d.toNat)) :
    mZero d U * y ≤ scaled d U y := by
  have hr := HubbardSurface.polaronR_pos d hu
  have hx : y * polaronR d U ^ (-d.toReal) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hy.1 (by positivity), (mul_le_mul_of_nonneg_right hy.2
      (by positivity)).trans_eq (inverse_volume d hu)⟩
  have he := inverse_volume d hu
  unfold scaled
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (initial_support hu hi _ hx) (by positivity))
  change polaronR d U ^ 2 * initial d U * y = _
  linear_combination -(polaronR d U ^ 2 * initial d U * y) * he

lemma price_bounds (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hi : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (hm : supportAt d U b m) :
    0 ≤ pressure d U b m ∧ pressure d U b m ≤ (m - mZero d U) * upper d b ∧
    mZero d U ≤ m := by
  have hr := HubbardSurface.polaronR_pos d hu
  have hupp : 0 < upper d b := mul_pos (by linarith only [hb.2]) (Sec1.rhoStarConst_pos d)
  have hl := tangent_scaled hu hi hm.1
  have hs := hm.2 0 ⟨le_rfl,by positivity⟩
  rw [show scaled d U 0 = 0 by simp [scaled,hubEnergy_zero]] at hs
  unfold pressure
  refine ⟨by linarith only [hs],by linarith only [hl],?_⟩
  exact le_of_mul_le_mul_right (by linarith only [hl,hs]) hupp

lemma support_excess (hu : 0 < U)
    (hi : HasDerivWithinAt (hubEnergy d U) (initial d U) (Set.Ici 0) 0)
    (hc : critical d U ∈ Set.Ioc (0:ℝ) 1) (hm : supportAt d U b m) :
    (m - mZero d U) * (rhoStarConst d - upper d b) ≤
      scaled d U (rhoStarConst d) - mZero d U * rhoStarConst d := by
  have hr := HubbardSurface.polaronR_pos d hu
  have hs : rhoStarConst d ≤ polaronR d U ^ d.toNat := by
    rw [← scaled_critical d hu]
    exact mul_le_of_le_one_right (by positivity) hc.2
  linarith only [tangent_scaled hu hi hm.1,hm.2 (rhoStarConst d)
    ⟨(Sec1.rhoStarConst_pos d).le,hs⟩]

theorem support_small (d : Dim) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ m : ℝ, supportAt d U b m →
      m - mZero d U ∈ Set.Icc (0:ℝ) δ ∧
      pressure d U b m ∈ Set.Icc (0:ℝ) (δ * rhoStarConst d) := by
  have hρ := Sec1.rhoStarConst_pos d
  have hgap : 0 < rhoStarConst d - upper d b := by
    unfold ExactHubbard.upper
    linarith only [mul_pos hb.1 hρ]
  have hlim := (critical_energy d).sub ((initial_limit d).mul_const (rhoStarConst d))
  rw [sub_self] at hlim
  filter_upwards [initial_exists d,critical_eventually d,eventually_gt_atTop (0:ℝ),
    hlim.eventually (gt_mem_nhds (mul_pos hδ hgap))] with U hi hc hu he
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := price_bounds hu hb hi hm
  have h₄ := le_of_mul_le_mul_right ((support_excess hu hi hc hm).trans (le_of_lt he)) hgap
  have h₅ : 0 < upper d b := mul_pos (by linarith only [hb.2]) hρ
  exact ⟨⟨sub_nonneg.mpr h₃,h₄⟩,h₁,h₂.trans
    (mul_le_mul h₄ (sub_nonneg.mp hgap.le) h₅.le hδ.le)⟩

end FromZero.Leaf
