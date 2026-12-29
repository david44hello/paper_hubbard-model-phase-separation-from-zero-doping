-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.DenseFloor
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

open Leaf
variable {D₀ : Setup} {b m η : ℝ}

def densitySide (d : Dim) (U b : ℝ) := upper d b * polaronR d U ^ (-d.toReal)

lemma density_side (hu : 0 < U) (hm : supportAt d U b m) :
    densitySide d U b ∈ Set.Icc (0:ℝ) 1 := by
  have hp := HubbardSurface.polaronR_pos d hu
  exact ⟨mul_nonneg hm.1.1 (by positivity),
    (mul_le_mul_of_nonneg_right hm.1.2 (by positivity)).trans_eq (inverse_volume d hu)⟩

def priceAt (d : Dim) (U m : ℝ) (L h : ℕ) :=
  polaronR d U ^ 2 * polaronR d U ^ d.toNat *
      (hubExcess d U L h + (rawHub d U L 0 - rawE d U 0)) -
    m * (polaronR d U ^ d.toNat * holeDensity d L h)

lemma price_at (hz : Applies D₀ U Z) (hu : 0 < U)
    {h : ℕ} (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) (he : expect (Z.ham U) ψ = rawH d L U h) (m : ℝ) :
    box Z U m (pureState (d := d) ψ hn) Finset.univ =
      priceAt d U m L h * volume d U L := by
  have hL : 3 ≤ L :=
    (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos L) hz.2.1)
  have hN := torusSites_pos_real d (L := L)
  have hr := HubbardSurface.polaronR_pos d hu
  have hc : chargeOp (d := d) Finset.univ ψ = ((h:ℝ):ℂ) • ψ := by
    rw [Complex.ofReal_natCast,chargeOp_univ_sectorH hh hψ]
  rw [box_total hz.2.2.1 hu hL,energy_total hz.2.2.1,pure_avg,contact_value hc hn,he,
    priceAt,hubExcess_eq_rawHub,rawHub_eq,rawH,torusE_eq]
  unfold contactRate volume holeDensity
  field_simp
  ring

lemma rounded_limits (hu : 0 < U) (hm : supportAt d U b m) :
    let k := rounded d (densitySide d U b)
    Tendsto (fun n => (k n:ℝ) / volume d U (side n)) atTop (𝓝 (upper d b)) ∧
    Tendsto (fun n => priceAt d U m (side n) (k n)) atTop (𝓝 (-Leaf.pressure d U b m)) := by
  intro k
  have hρ := density_side hu hm
  have ht := (density_rounded d hρ.1).const_mul (polaronR d U ^ d.toNat)
  have he : polaronR d U ^ d.toNat * densitySide d U b = upper d b := by
    rw [densitySide,mul_left_comm,inverse_volume d hu,mul_one]
  rw [he] at ht
  have hz := hasLimit_rawHub d hu.le 0 ⟨le_rfl,zero_le_one⟩ side (fun _ => 0)
    (fun n => ⟨side_size n,Nat.zero_le _⟩) side_top (by simp [holeDensity])
  have h₁ := limit_rounded_hub (thermoH d U hu) hρ
  have h₂ := ((h₁.add (hz.sub_const (rawE d U 0))).const_mul
    (polaronR d U ^ 2 * polaronR d U ^ d.toNat)).sub (ht.const_mul m)
  rw [sub_self,add_zero] at h₂
  constructor
  · exact ht.congr fun n => by
      dsimp [holeDensity,volume,k]
      rw [div_div_eq_mul_div]
      ring
  rw [Leaf.pressure,neg_sub]
  exact h₂

theorem dense_reference (hu : 0 < U) (hm : supportAt d U b m) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ Z : Potential d L, Applies D₀ U Z →
      ∃ h ≤ torusSites d L, ∃ ψ ∈ sectorH d L h, ∃ hn : ‖ψ‖ = 1,
        |(h:ℝ) / volume d U L - upper d b| ≤ η ∧
        expect (Z.ham U) ψ = rawH d L U h ∧
        box Z U m (pureState (d := d) ψ hn) Finset.univ ≤
          (-Leaf.pressure d U b m + η) * volume d U L := by
  obtain ⟨h₁,h₂⟩ := rounded_limits hu hm
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp h₁ η hη).and
    (h₂.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))))
  filter_upwards [eventually_ge_atTop (2*N+4)] with L hL
  intro inst Z hz
  have h4 := hz.2.1
  have hside : L = side (L/2-2) := by unfold side; omega
  generalize hn : L/2-2 = n at hside
  subst L
  obtain ⟨hd,hp⟩ := hN n (by unfold side at hL; omega)
  rw [Real.dist_eq] at hd
  have hk := rounded_le d (density_side hu hm) n
  obtain ⟨ψ,hψ,h1,he⟩ := transformed_trial hz hk
  exact ⟨_,hk,ψ,hψ,h1,hd.le,he,(price_at hz hu hk hψ h1 he m).le.trans
    (mul_le_mul_of_nonneg_right hp.le (volume_pos _ _ hu).le)⟩

end FromZero.Patch
