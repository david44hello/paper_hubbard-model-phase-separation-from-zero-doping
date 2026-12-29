-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.HotAllocation
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FromZero.Labels FromZero.Leaf
open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open Exterior (kept Price)
variable {L p l r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L} {t : Draw .d3 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
  {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ}
variable {a z : Sites .d3 L} {U c₅ C : ℝ} {ψ : Vec .d3 L} {π : Law (Region .d3 L)}

lemma count_enlarged (ha : a ∈ corners .d3 L G.q) (Y : Region .d3 L) :
    blockCount (G.grid.χ a) Y ≤ ((Y ∩ enlarged .d3 L G.q a).card:ℝ) := by
  have h (x) (hx : G.grid.χ a x ≠ 0) : x ∈ enlarged .d3 L G.q a := by
    obtain ⟨z,hz,hxz⟩ := G.grid.support a ha x hx
    have hd : torusMaxDist (foot G x) a ≤ 1*G.q :=
      torusMaxDist_corners_le_of_mem_cube G.grid.positive G.grid.divides
        (Whitney.cornerOf_mem_corners _) ha (foot_mem G x) hz (by omega)
    exact Finset.mem_biUnion.mpr ⟨foot G x,Finset.mem_filter.mpr
      ⟨Whitney.cornerOf_mem_corners _,by simpa using hd⟩,foot_mem G x⟩
  unfold blockCount
  rw [← Finset.sum_subset Finset.inter_subset_left
    (s₁ := Y ∩ enlarged .d3 L G.q a) (s₂ := Y) (f := fun x => G.grid.χ a x ^ 2)
    (fun x hx hn => by
      have hz := not_ne_iff.mp (mt (h x) (fun he => hn (Finset.mem_inter.mpr ⟨hx,he⟩)))
      rw [hz]; norm_num)]
  refine (Finset.sum_le_sum (fun x _ => show G.grid.χ a x ^ 2 ≤ (1:ℝ) by
    have hh := G.grid.range a ha x
    nlinarith [hh.1,hh.2])).trans_eq (by simp)

lemma raw_bound (hR : 0 < R) (ha : a ∈ corners .d3 L G.q)
    (hpos : ∀ u, T.avg (fun e => e.post.mean u) = ∑ i, ∑ η, u (holes η) * ‖coord F i η‖^2) :
    let s₁ := (G.q:ℝ)/R
    T.avg (fun e => cubeOcc e.raw G.grid R a) ≤
      occupation .d3 (enlarged .d3 L G.q a) F / (rhoStarConst .d3 * s₁ ^ 3) := by
  intro s₁
  let m := rhoStarConst .d3 * s₁^3
  have hm : 0 < m := mul_pos (Sec1.rhoStarConst_pos .d3)
    (pow_pos (div_pos (Nat.cast_pos.mpr G.grid.positive) hR) _)
  simp_rw [SpinRow.count,hpos]
  rw [← occupation_register]
  simp only [occupation,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun η _ => ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (G.count_enlarged ha _) (sq_nonneg _)) hm.le

def gainHotFactor (C C₂ : ℝ) := 1 + (1+C₂+C)/rhoStarConst .d3

lemma hot_factor_one (hc : 0 ≤ C) (h₂ : 0 ≤ C₂) : 1 ≤ gainHotFactor C C₂ :=
  le_add_of_nonneg_right (div_nonneg (by positivity) (Sec1.rhoStarConst_pos .d3).le)

lemma hot_size {x y k v a m : ℝ} (hm : 0 < m) (hv : 0 < v) (hc : 0 ≤ C)
    (ha : v ≤ a) (hx : x ≤ y / (m*v)) (hy : y ≤ k + C*v)
    (hk : k ≤ (1+C₂)*a) :
    1 + x ≤ (1 + (1+C₂+C)/m)/v * a := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hv,add_mul,one_mul,add_mul,one_mul,div_mul_eq_mul_div]
  have he := (le_div_iff₀ (mul_pos hm hv)).mp hx
  have hh : x*v ≤ (1+C₂+C)*a/m := by
    rw [le_div_iff₀ hm]
    linarith only [he,hy,hk,mul_le_mul_of_nonneg_left ha hc]
  exact add_le_add ha hh

lemma base_scale_eq (U : ℝ) :
    G.scale U 0 = (G.q:ℝ) / polaronR .d3 U := by
  simp [scale,sideAt,G.base]

theorem hot_price (hu : 0 < U) (hc : 0 ≤ C) (h₂ : 1 ≤ C₂)
    (hr : 10 ≤ r) (hrM : r+10 ≤ G.M) (hn : nsq F = 1)
    (ha : a ∈ corners .d3 L G.q)
    (hd : withinDist .d3 L G.q (FromZero.Leaf.phase G s) 1 a)
    (hhot : a ∈ G.halo s r (polaronR .d3 U) C₂ F)
    (hpos : ∀ u, T.avg (fun e => e.post.mean u) = ∑ i, ∑ η, u (holes η) * ‖coord F i η‖^2)
    (hocc : occupation .d3 (enlarged .d3 L G.q a) F ≤
      Heat.fiveEnergy .d3 (polaronR .d3 U) G.q F a + C * G.scale U 0^3) :
    1 + T.avg (fun e => cubeOcc e.raw G.grid (polaronR .d3 U) a) ≤
      gainHotFactor C C₂ / G.scale U 0 ^ 3 * G.allocation s r (polaronR .d3 U) C₂ F a := by
  let R := polaronR .d3 U
  have hR := polaronR_pos .d3 hu
  have hv := G.allocation_large hhot
  have hs := FromZero.unit_volume_pos G hu 0
  have hh := G.raw_bound hR ha hpos
  rw [G.base_scale_eq] at hs hocc ⊢
  have hk : Heat.fiveEnergy .d3 R G.q F a ≤ (1+C₂)*G.allocation s r R C₂ F a := by
    by_cases hl : a ∈ G.lit s r R C₂ F
    · refine le_trans ?_ (le_mul_of_one_le_left (G.allocation_nn s r hR C₂ F a) (by linarith))
      rw [allocation,ite_eq_left hl,ite_eq_left hhot]
      exact le_add_of_nonneg_right (by positivity)
    have h₁ := G.low_energy hrM hn ha
      (withinDist_mono (by omega : 1 ≤ r-8) hd) hl
    exact h₁.trans (mul_le_mul (by linarith) hv (by positivity) (by linarith))
  exact hot_size (Sec1.rhoStarConst_pos .d3) (pow_pos hs 3) hc hv hh hocc hk

end ExactHubbard.Layout
