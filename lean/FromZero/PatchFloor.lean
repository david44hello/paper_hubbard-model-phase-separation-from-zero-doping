-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SiteEnergy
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


def pureState (ψ : Vec d L) (hn : ‖ψ‖ = 1) : Ensemble d L :=
  ⟨1,fun _ => ψ,by simp [hn]⟩

lemma pure_avg (hn : ‖ψ‖ = 1) (Q : Op d L) :
    (pureState (d := d) ψ hn).avg Q = expect Q ψ := by
  change (∑ _i : Fin 1, expect Q ψ) = expect Q ψ
  simp

lemma avg_sum {α : Type} (f : Ensemble d L) (I : Finset α) (Q : α → Op d L) :
    f.avg (∑ i ∈ I, Q i) = ∑ i ∈ I, f.avg (Q i) := by
  simp only [Ensemble.avg,Spin.expect_sum]
  rw [Finset.sum_comm]

lemma energy_total (hz : Z.good U C ε r) (μ : ℝ) (f : Ensemble d L) :
    energy Z U μ f Finset.univ =
      polaronR d U ^ 2 * (f.avg (tilted Z U μ) - rawE d U 0 * torusSites d L) := by
  rw [energy]
  simp only [siteEnergy,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ]
  rw [← avg_sum,site_sum hz]
  have he : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  rw [he,mul_comm (torusSites d L : ℝ)]

theorem pure_grand {h : ℕ} (hz : Z.good U C ε r) (hu : 0 < U)
    (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) :
    energy Z U (mZero d U) (pureState (d := d) ψ hn) Finset.univ = grandCost Z U h ψ := by
  rw [energy_total hz,pure_avg,grand_tilt hu hh hψ hn]

lemma avg_min (f : Ensemble d L) (Q : Op d L) :
    groundEnergy Q ⊤ ≤ f.avg Q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    lower_homogeneous Q (ψ := f.v i) Submodule.mem_top
  rw [← Finset.mul_sum,f.unit,mul_one] at h
  exact h

def Floor (Z : Potential d L) (U η : ℝ) :=
  ∀ f : Ensemble d L, -(η * volume d U L) ≤ energy Z U (mZero d U) f Finset.univ

theorem total_floor (d : Dim) :
    ∀ᶠ U : ℝ in atTop, ∀ η : ℝ, 0 < η →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ D : Setup, ∀ Z : Potential d L, Applies D U Z →
        Floor Z U η := by
  filter_upwards [initial_exists d,Leaf.initial_bounds d,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (4*d.toReal)] with U hi hs hu hu'
  have hr := HubbardSurface.polaronR_pos d hu
  intro η hη
  let δ := η / polaronR d U ^ d.toNat / polaronR d U ^ 2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [raw_floor hu hi hδ] with L hf
  intro inst D Z ha f
  have h4 := ha.2.1
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos L) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  have h₁ := mul_le_mul_of_nonneg_left
    ((tilted_floor hu hu' hs.2 hev ha (hf hev)).trans (avg_min f _)) (sq_nonneg (polaronR d U))
  have he : polaronR d U ^ 2 * δ * torusSites d L = η * volume d U L := by
    unfold δ volume
    field_simp
  rw [energy_total ha.2.2.1]
  unfold rawFloor at h₁
  linarith only [h₁,he]

end FromZero.Patch
