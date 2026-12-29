-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.GridAverage
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U C ν ε η β : ℝ} {ψ : Vec d L} {h k : ℕ} {Z : Potential d L} {Y : RotationAt d L}

def signChoice (d : Dim) {L : ℕ} [NeZero L] (t : V d L) :=
  (Swap.gauge_exists (comapSign (Spin.shiftO (d := d) t) (stdSign _))).choose

lemma validChoice (d : Dim) {L : ℕ} [NeZero L] (t : V d L) :
    Spin.shiftSigns (d := d) t (signChoice d t) :=
  (Swap.gauge_exists (comapSign (Spin.shiftO (d := d) t) (stdSign _))).choose_spec

def shiftBy (d : Dim) {L : ℕ} [NeZero L] (t : V d L) (ψ : Vec d L) :=
  Spin.pull (Spin.shiftO (d := d) t) (signChoice d t) ψ

lemma shift_total (ψ : Vec d L) (P : ℝ → Prop) :
    (∑ y : V d L, shiftGrid G (fun t => signChoice d (4 • t)) (shiftBy d y ψ) P) =
      (torusSites d L:ℝ) * ((G.centers G.k).card:ℝ) *
        totalTest (d := d) (pureOp ψ) P (G.sideAt G.k) := by
  let F := test (d := d) (pureOp ψ) P (G.sideAt G.k)
  have reindex (t z : V d L) :
      (∑ y, F (y+(4 • t+z))) = ∑ y, F y := Equiv.sum_comp (Equiv.addRight _) F
  have he (y t z : V d L) :
      test (d := d) (pureOp (shifted (d := d) (fun t => signChoice d (4 • t)) t
        (shiftBy d y ψ))) P (G.sideAt G.k) z = F (y+(4 • t+z)) := by
    rw [shifted,shiftBy,test_translate (validChoice d _),test_translate (validChoice d _)]
  unfold shiftGrid gridSum
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := G.centers G.k),reindex]
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,
    show Fintype.card (V d L) = torusSites d L from card_site _ _,mul_assoc]
  exact mul_left_comm _ _ _

def goalCost (d : Dim) (η β : ℝ) := η * β * rhoStarConst d / 16

lemma goalCost_pos (d : Dim) (he : 0 < η) (hb : 0 < β) : 0 < goalCost d η β := by
  have := Sec1.rhoStarConst_pos d
  unfold goalCost
  positivity

lemma goalCost_eq (U η β : ℝ) :
    16 * goalCost d η β * (torusSites d L:ℝ) * volume d U L =
      (β*topSize G U) * (((G.centers G.k).card:ℝ) * (η * torusSites d L)) := by
  rw [← volume_for_grid G U,goalCost,topSize]
  ring

lemma grid_charge_eq (hu : 0 < U) (h : ℕ) :
    (torusSites d L:ℝ) * (h/(3*topSize G U)) =
      ((G.centers G.k).card:ℝ) * (h/(3*critical d U)) := by
  have ha : 0 < topSize G U := mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu _) _)
  have hc : 0 < critical d U := mul_pos (Sec1.rhoStarConst_pos d)
    (Real.rpow_pos_of_pos (HubbardSurface.polaronR_pos d hu) _)
  have he := topSize_total G hu
  field_simp
  linarith only [congrArg (fun x : ℝ => x * (h:ℝ)) he]

def OriginsAt (d : Dim) {L : ℕ} [NeZero L] (ψ : Vec d L) (h : ℕ) (U ν ε ℓ η : ℝ) (q : ℕ) :=
  let a := rhoStarConst d * ℓ ^ d.toNat
  totalTest (d := d) (pureOp ψ) (bad ν ε a) q ≤ η * torusSites d L ∧
  (h:ℝ)/(3 * critical d U) ≤ totalTest (d := d) (pureOp ψ) (rich ν a) q + η * torusSites d L

theorem all_origins (hu : 0 < U) (hp : 0 < β)
    (hall : ∀ y : V d L, let φ := shiftBy d y ψ
      let a := topSize G U
      let r := β*a
      let N := (torusSites d L:ℝ)
      let g := fun t : V d L => signChoice d (4 • t)
      r * shiftGrid G g φ (bad ν ε a) ≤ 16*goalCost d η β*N*volume d U L ∧
      r * (N * (h/(3*a)) - shiftGrid G g φ (rich ν a)) ≤ 16*goalCost d η β*N*volume d U L) :
    OriginsAt d ψ h U ν ε (G.scale U G.k) η (G.sideAt G.k) := by
  have hr : 0 < β * topSize G U := mul_pos hp
    (mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (unit_volume_pos G hu _) _))
  have hn := torusSites_pos_real d (L := L)
  have hM := grid_positive G
  have hA (y : V d L) := (hall y).1
  have hB (y : V d L) := (hall y).2
  simp_rw [goalCost_eq G U η β,grid_charge_eq G hu h,mul_le_mul_iff_right₀ hr] at hA hB
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun y _ => hA y
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun y _ => hB y
  have he : Fintype.card (V d L) = torusSites d L := card_site _ _
  rw [shift_total,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,he,← mul_assoc] at h₁
  rw [Finset.sum_sub_distrib,shift_total,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,he] at h₂
  constructor
  · exact le_of_mul_le_mul_left h₁ (mul_pos hn hM)
  · apply le_of_mul_le_mul_left _ (mul_pos hn hM)
    change _ ≤ (torusSites d L:ℝ) * (G.centers G.k).card *
      (totalTest (d := d) (pureOp ψ) (rich ν (topSize G U)) (G.sideAt G.k) +
        η * torusSites d L)
    linarith only [h₂]

end FromZero
