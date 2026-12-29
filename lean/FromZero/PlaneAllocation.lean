-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlanePayment
public import FromZero.AdjacentMarks
public import FromZero.PlaneAllowance
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FromZero.Leaf FromZero.Patch
open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open Exterior (kept Price)
variable {L p l r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {a z : Sites .d2 L} {U c₅ C : ℝ} {ψ : Vec .d2 L} {π : Law (Region .d2 L)}

abbrev planeLit (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family ι .d2 L) :=
  Heat.hotCubesAt .d2 L G.q G.M R C₂ (FromZero.Leaf.phase G s) F r

abbrev planeHalo (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family ι .d2 L) :=
  Heat.hotZone .d2 L G.q G.M R C₂ (FromZero.Leaf.phase G s) F r

def planeAllocation (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family ι .d2 L) (a : Sites .d2 L) :=
  (if a ∈ G.planeLit s r R C₂ F then Heat.fiveEnergy .d2 R G.q F a else 0) +
    (if a ∈ G.planeHalo s r R C₂ F then ((G.q:ℝ)/R)^2 else 0)

lemma planar_allocation_nn (s : G.Record) (r : ℕ) (_hR : 0 < R) (C₂ : ℝ) (F : Heat.Family ι .d2 L)
    (a : Sites .d2 L) : 0 ≤ G.planeAllocation s r R C₂ F a := by
  unfold planeAllocation
  exact add_nonneg (ite_nonneg (Heat.fiveEnergy_nonneg _ _ _ _) le_rfl)
    (ite_nonneg (by positivity) le_rfl)

def planeHeatBill (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family ι .d2 L) :=
  1 / (2 * (5:ℝ)^Dim.d2.toNat) *
    ∑ a ∈ G.planeLit s r R C₂ F, Heat.fiveEnergy .d2 R G.q F a

lemma planar_allocation_sum (s : G.Record) (r : ℕ) (_hR : 0 < R) (h₂ : 1 ≤ C₂)
    (hn : nsq F = 1) :
    (∑ a ∈ corners .d2 L G.q, G.planeAllocation s r R C₂ F a) ≤
      6100 * G.planeHeatBill s r R C₂ F := by
  let A := G.planeLit s r R C₂ F
  let B := G.planeHalo s r R C₂ F
  let E := ∑ a ∈ A, Heat.fiveEnergy .d2 R G.q F a
  have ha : A ⊆ corners .d2 L G.q := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have hb : B ⊆ corners .d2 L G.q := hot_corners s r R C₂ F
  have hc : (B.card:ℝ) ≤ A.card * (11:ℝ)^2 := by
    have he : B.card ≤ A.card * 11^2 := by
      refine Finset.card_biUnion_le.trans ?_
      simpa [Dim.toNat] using Finset.sum_le_sum (s := A) fun Q _ =>
        neighborhood_card (d := .d2) (L := L) (q := G.q) (r := 5) Q
    exact_mod_cast he
  have hk : (A.card:ℝ) * ((G.q:ℝ)/R)^2 ≤ E := by
    have h : ∑ _a ∈ A, ((G.q:ℝ)/R)^2 ≤ E := by
      refine Finset.sum_le_sum fun a ha' => ?_
      have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).2.2
      rw [hn,mul_one] at h'
      exact (le_mul_of_one_le_left (by positivity) h₂).trans h'
    rwa [Finset.sum_const,nsmul_eq_mul] at h
  have he : G.planeHeatBill s r R C₂ F = 1/50*E := by
    unfold planeHeatBill
    norm_num [Dim.toNat]; rfl
  rw [he]
  dsimp only [A] at ha
  dsimp only [B] at hb
  simp only [planeAllocation,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr ha,Finset.inter_eq_right.mpr hb,Finset.sum_const,nsmul_eq_mul]
  change E + (B.card:ℝ) * ((G.q:ℝ)/R)^2 ≤ _
  linarith only [hk,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ((G.q:ℝ)/R)^2)]

lemma planar_low_energy (hrM : r+10 ≤ G.M) (hn : nsq F = 1)
    (ha : a ∈ corners .d2 L G.q) (hc : withinDist .d2 L G.q (FromZero.Leaf.phase G s) (r-8) a)
    (h : a ∉ G.planeLit s r R C₂ F) :
    Heat.fiveEnergy .d2 R G.q F a ≤ C₂ * ((G.q:ℝ)/R)^2 := by
  by_contra! he
  refine h (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,withinDist_mono (by omega) hc,?_⟩,hc⟩)
  rw [hn,mul_one]
  exact he.le

lemma planar_outside_lit (h : a ∉ G.planeHalo s r R C₂ F) : a ∉ G.planeLit s r R C₂ F :=
  fun hx => h (Finset.mem_biUnion.mpr ⟨a,hx,Absorb.mem_neighborhood_self G.q 5 a⟩)

lemma planar_allocation_large (ha : a ∈ G.planeHalo s r R C₂ F) :
    ((G.q:ℝ)/R)^2 ≤ G.planeAllocation s r R C₂ F a := by
  rw [planeAllocation,ite_eq_left ha]
  exact le_add_of_nonneg_left (ite_nonneg (Heat.fiveEnergy_nonneg _ _ _ _) le_rfl)

end ExactHubbard.Layout
