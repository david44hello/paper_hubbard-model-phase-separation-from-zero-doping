-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.InitialLimit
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

open Clean HubbardCoexistence.Phys
variable {I : SetOfSites d L} {h : ℕ} {ψ : Vec d L} {Z : Potential d L}
    {κ K C ε μ : ℝ} {s : Seeds (V d L)}

def ExcessBound (d : Dim) (U η : ℝ) (L : ℕ) [NeZero L] :=
  ∀ D : Setup, ∀ Z : Potential d L, Applies D U Z →
    ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
    polaronR d U ^ 2 * defectExcess Z U (mZero d U) ψ ≤ grandCost Z U h ψ + η * volume d U L

/-- The thermodynamic floor is uniform over sectors and is available
before selecting any partition into regions or any state on a leaf. -/
theorem uniform_floor (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ExcessBound d U η L := by
  filter_upwards [initial_exists d,initial_bounds d,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4*d.toReal)] with U hi hs hu hu'
  have hr := HubbardSurface.polaronR_pos d hu
  intro η hη
  let δ := η / polaronR d U ^ d.toNat / polaronR d U ^ 2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [raw_floor hu hi hδ] with L hf
  intro inst D Z ha h hh ψ hψ hn
  have h4 := ha.2.1
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos L) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  have h₁ := mul_le_mul_of_nonneg_left (tilted_floor hu hu' hs.2 hev ha (hf hev))
    (sq_nonneg (polaronR d U))
  have he : polaronR d U ^ 2 * δ * torusSites d L = η * volume d U L := by
    unfold δ volume
    field_simp
  rw [grand_tilt hu hh hψ hn]
  unfold rawFloor at h₁
  unfold defectExcess
  linarith only [h₁,he]

end FromZero.Leaf
