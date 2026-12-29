-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.KernelMass
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

private lemma am_ball_card_bound (d : Dim) (r : ℕ) :
    ∃ N : ℕ, ∀ L : ℕ, ∀ [NeZero L], ∀ x : V d L,
      (Finset.univ.filter
        (fun y : V d L => distance (d := d) x y ≤ (r : ℝ))).card ≤ N := by
  obtain ⟨M, _, hM⟩ := kernel_mass d
  let K : ℝ := (1 + (r : ℝ)) ^ (3 * d.toNat + 3)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (K * M)
  refine ⟨N, ?_⟩
  intro L inst x
  let S : Finset (V d L) :=
    Finset.univ.filter (fun y => distance (d := d) x y ≤ (r : ℝ))
  have hpoint (y : V d L) (hy : distance (d := d) x y ≤ (r : ℝ)) :
      1 ≤ K * kernel d.toNat (distance (d := d)) x y := by
    have h := kernel_le_of_dist_le
      (n := d.toNat) (dist := distance (d := d) (L := L))
      (fun a b => distance_nonneg (d := d) a b)
      (fun a b c => distance_triangle (d := d) a b c)
      (show (0 : ℝ) ≤ (r : ℝ) by positivity)
      (x := x) (y := x) (z := y) hy
    simpa [K, kernel, distance_self] using h
  have hcard : (S.card : ℝ) ≤ K * M := by
    calc
      (S.card : ℝ) = ∑ y ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ y ∈ S, K * kernel d.toNat (distance (d := d)) x y := by
        apply Finset.sum_le_sum
        intro y hy
        exact hpoint y (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y : V d L, K * kernel d.toNat (distance (d := d)) x y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro y _ _
        exact mul_nonneg hK
          (le_of_lt (kernel_pos
            (fun a b => distance_nonneg (d := d) a b) x y))
      _ = K * ∑ y : V d L, kernel d.toNat (distance (d := d)) x y := by
        rw [Finset.mul_sum]
      _ ≤ K * M := mul_le_mul_of_nonneg_left (hM L x) hK
  change S.card ≤ N
  exact_mod_cast hcard.trans hN

private lemma am_anchored_card_le {d : Dim} {r N L : ℕ} [NeZero L]
    (X : Config (V d L)) (x : V d L)
    (hball : (Finset.univ.filter
      (fun y : V d L => distance (d := d) x y ≤ (r : ℝ))).card ≤ N) :
    ((Finset.univ.filter (addition (distance (d := d)) r X)).filter
      (fun B => x ∈ holes B)).card ≤ 2 ^ (2 * N) := by
  let S : Finset (V d L) :=
    Finset.univ.filter (fun y => distance (d := d) x y ≤ (r : ℝ))
  let U : Config (V d L) := (Finset.univ : Finset Bool) ×ˢ S
  let Bs : Finset (Config (V d L)) :=
    Finset.univ.filter (addition (distance (d := d)) r X)
  have hU : U.card ≤ 2 * N := by
    simpa [U, S] using Nat.mul_le_mul_left 2 hball
  have hsub : (Bs.filter (fun B => x ∈ holes B)) ⊆ U.powerset := by
    intro B hB
    obtain ⟨hB, hx⟩ := Finset.mem_filter.mp hB
    have ha : addition (distance (d := d)) r X B :=
      (Finset.mem_filter.mp hB).2
    have hxB : (false, x) ∈ B := by
      simpa [holes] using hx
    apply Finset.mem_powerset.mpr
    intro u hu
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ha.2.2.2.2 (false, x) hxB u hu⟩
  calc
    _ ≤ U.powerset.card := Finset.card_le_card hsub
    _ = 2 ^ U.card := by simp
    _ ≤ 2 ^ (2 * N) := by
      gcongr

theorem sum_additions_le (d : Dim) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ X : Config (V d L),
      ∀ f : Config (V d L) → ℝ, ∀ g : V d L → ℝ, (∀ x, 0 ≤ g x) →
      (∀ B, addition (distance (d := d)) r X B → ∀ x ∈ holes B, f B ≤ g x) →
      (∑ B ∈ Finset.univ.filter (addition (distance (d := d)) r X), f B) ≤
        C * ∑ x, g x := by
  obtain ⟨N, hN⟩ := am_ball_card_bound d r
  refine ⟨(2 : ℝ) ^ (2 * N), by positivity, ?_⟩
  intro L inst X f g hg hf
  let Bs : Finset (Config (V d L)) :=
    Finset.univ.filter (addition (distance (d := d)) r X)
  have hcount (x : V d L) :
      ((Bs.filter (fun B => x ∈ holes B)).card : ℝ) ≤
        (2 : ℝ) ^ (2 * N) := by
    have hc := am_anchored_card_le
      (d := d) (r := r) (N := N) X x (hN L x)
    exact_mod_cast hc
  have hf_sum (B : Config (V d L)) (hB : B ∈ Bs) :
      f B ≤ ∑ x ∈ holes B, g x := by
    have ha : addition (distance (d := d)) r X B :=
      (Finset.mem_filter.mp hB).2
    obtain ⟨x, hx⟩ := ha.2.1
    exact (hf B ha x hx).trans
      (Finset.single_le_sum (fun y _ => hg y) hx)
  change (∑ B ∈ Bs, f B) ≤ (2 : ℝ) ^ (2 * N) * ∑ x, g x
  calc
    (∑ B ∈ Bs, f B) ≤ ∑ B ∈ Bs, ∑ x ∈ holes B, g x :=
      Finset.sum_le_sum hf_sum
    _ = ∑ B ∈ Bs, ∑ x : V d L, if x ∈ holes B then g x else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      calc
        (∑ x ∈ holes B, g x) =
            ∑ x ∈ holes B, if x ∈ holes B then g x else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          simp only [ite_eq_left hx]
        _ = ∑ x : V d L, if x ∈ holes B then g x else 0 := by
          apply Finset.sum_subset (Finset.subset_univ (holes B))
          intro x _ hx
          simp only [ite_eq_right hx]
    _ = ∑ x : V d L, ∑ B ∈ Bs, if x ∈ holes B then g x else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ x : V d L, ((Bs.filter (fun B => x ∈ holes B)).card : ℝ) * g x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x : V d L, (2 : ℝ) ^ (2 * N) * g x := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_right (hcount x) (hg x)
    _ = (2 : ℝ) ^ (2 * N) * ∑ x, g x := by
      rw [Finset.mul_sum]

end FromZero.Match
