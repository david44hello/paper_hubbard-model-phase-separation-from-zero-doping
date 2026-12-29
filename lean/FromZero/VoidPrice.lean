-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RefSelection
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf
variable {G : Layout d L} {t : G.Record} {D₀ : Setup} {b c δ S η : ℝ} {M h : ℕ}

def widthPrice (d : Dim) (D₀ : Setup) :=
  4 * surfaceRate d D₀.C₀ + referenceRate d D₀

lemma surface_pos (d : Dim) (hc : 0 < C) : 0 < surfaceRate d C :=
  add_pos_of_pos_of_nonneg (faceFactor_pos d hc) (by positivity)

lemma widthPrice_pos (d : Dim) (D₀ : Setup) : 0 < widthPrice d D₀ :=
  add_pos (mul_pos (by norm_num) (surface_pos d D₀.hc)) (reference_pos d D₀)

/-- Conditions on the lattice side q and the repulsion that allow both
defect and surface charges of the undoped cut to be absorbed. -/
def Cheap (G : Layout d L) (D₀ : Setup) (U δ : ℝ) :=
  D₀.s₀ + 1 ≤ G.q ∧
  widthPrice d D₀ * (areaScale d (D₀.s₀+1) * collarFactor d G.M (G.scale U 0)) / G.q ≤ δ ∧
  12 * (d.toNat:ℝ) * 4 ≤ δ*U ∧
  12 * (d.toNat:ℝ) * (2 * G.scale U 0 ^ (d.toNat+2)) ≤ δ*U

theorem inexpensive (d : Dim) (D₀ : Setup) (M : ℕ) (hS : 1 ≤ S) (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L,
      rangeOf G M G.k U S → Cheap G D₀ U δ := by
  let F := fun s : ℝ =>
    widthPrice d D₀ * (areaScale d (D₀.s₀+1) * collarFactor d M s)
  have hr : Tendsto (polaronR d) atTop atTop := by
    have ht := (FixedU.size_large d).comp FixedU.small_exchange
    exact ht.congr fun U => by
      simp [Function.comp_apply,show 4 / exchangeJ U = U from exchange_of_inverse U]
  filter_upwards [eventually_gt_atTop (0:ℝ),hr.eventually_ge_atTop (D₀.s₀+1:ℕ),
    hr.eventually_ge_atTop (F (S+1) / δ),eventually_ge_atTop (12*(d.toNat:ℝ)*4/δ),
    eventually_ge_atTop (12*(d.toNat:ℝ)*(2*(S+1)^(d.toNat+2))/δ)] with U hu h₁ h₂ h₃ h₄
  intro L inst G hg
  have hs := hS.trans hg.2.2.2.1
  have hq : polaronR d U ≤ G.q := by
    rw [q_scale G hu]
    exact le_mul_of_one_le_left (HubbardSurface.polaronR_pos d hu).le hs
  have hq' : (0:ℝ) < G.q := Nat.cast_pos.mpr G.grid.positive
  have hw := widthPrice_pos d D₀
  have ha : 0 ≤ areaScale d (D₀.s₀+1) := by unfold areaScale; positivity
  have hp := zero_lt_one.trans_le hs
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (h₁.trans hq),?_,(div_le_iff₀' hδ).mp h₃,?_⟩
  · rw [hg.2.1,div_le_iff₀ hq']
    refine le_trans ?_ ((div_le_iff₀' hδ).mp (h₂.trans hq))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (collarFactor_mono d M hp.le hg.2.2.2.2) ha) hw.le
  refine le_trans ?_ ((div_le_iff₀' hδ).mp h₄)
  have hle := hg.2.2.2.2
  gcongr

end FromZero.Patch
