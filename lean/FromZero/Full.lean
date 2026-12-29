-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.ReadRule
public import FromZero.EstimateTail
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

lemma n_subdivision (i : ℕ) (a : V d L) :
    n G X i a = ∑ y ∈ G.baseSet i a, n G X 0 y := by
  unfold n count
  simp_rw [base_profile]
  rw [Finset.sum_comm (s := G.baseSet i a)]
  exact Finset.sum_congr rfl fun x _ => by rw [Layout.χsq, Finset.sum_mul]

lemma n_sum {h : ℕ} (hh : h ≤ torusSites d L) (hX : X.card = torusSites d L - h) :
    ∑ x ∈ G.centers 0, n G X 0 x = (h:ℝ) := by
  rw [base_corners]
  simp_rw [n,base_profile]
  exact total_on_cubes hh hX G.grid

lemma full_base_bound (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) {i : ℕ} (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) (hf : G.tag s i a = .full) :
    ∑ x ∈ G.baseSet i a, n G X 0 x ≤
      ∑ _x ∈ G.baseSet i a, 3 * (rhoStarConst d * G.scale U 0 ^ d.toNat) := by
  rw [← n_subdivision,Finset.sum_const,nsmul_eq_mul,block_size G hi]
  have hs : G.scale U i = (G.mult i:ℝ) * G.scale U 0 := by
    simp [Layout.scale,Layout.sideAt,G.base,mul_div_assoc]
  refine (full_count G hu hb hx hi ha hf).trans_eq ?_
  rw [hs, mul_pow,Nat.cast_pow]
  ring

lemma internal_full (hs : s ∈ leaves G) {i : ℕ} (hi : i+1 ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers (i+1)) (ht : G.tag s (i+1) a ≠ .none)
    (he : ¬ G.expanded s (i+1) a) :
    G.tag s (i+1) a = .full ∧ G.baseSet (i+1) a ⊆ F G s := by
  have hn := (Finset.mem_filter.mp hs).2.2 (i+1) a
  have hact : G.active s (i+1) a := ⟨hi,Nat.succ_pos _,ha,ht,he⟩
  constructor
  · rcases (tag_legal G hs ht).2.2 with hf|hf
    · exact hf
    · exact (hn ⟨hact,.inl (by simpa using hf)⟩).elim
  · intro x hx
    rw [block_membership G hi ha] at hx
    obtain ⟨hc,hinc⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨by rwa [base_corners],fun hN => ?_⟩
    exact hn ⟨hact,.inr ⟨x,hN,x,self_mem_cube G.grid.positive _,x,hinc,
      by rw [Whitney.torusMaxDist_self]; simp⟩⟩

/-- Charge minus the cap on the full part of a block. -/
def imbalance (U : ℝ) (s : G.Record) (X : Occupation d L) (x : V d L) :=
  if x ∈ F G s then n G X 0 x - 3*(rhoStarConst d * G.scale U 0 ^ d.toNat) else 0

lemma block_balance (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) (hs : s ∈ leaves G)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) (ht : G.tag s i a ≠ .none) :
    ∑ x ∈ G.baseSet i a, imbalance G U s X x ≤ 0 := by
  induction i generalizing a with
  | zero =>
    rw [base_zero, Finset.sum_singleton,imbalance]
    split
    · rename_i hf
      have hlegal := (tag_legal G hs ht).2.2
      have hfull : G.tag s 0 a = .full := by
        rcases hlegal with H|H
        · exact H
        · exact ((Finset.mem_sdiff.mp hf).2 ((in_cells G fine a).mpr
            ⟨ha,by simpa using H⟩)).elim
      exact sub_nonpos.mpr (full_count G hu hb hx hi ha hfull)
    · exact le_rfl
  | succ i ih =>
    by_cases he : G.expanded s (i+1) a
    · rw [decompose_children G _ hi ha]
      refine Finset.sum_nonpos fun y hy => ?_
      obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
      exact ih (by omega) hy (children_read G hs hi ha he _ hy hy')
    · obtain ⟨hf,hsub⟩ := internal_full G hs hi ha ht he
      have hh := full_base_bound G hu hb hx hi ha hf
      rw [← sub_nonpos,← Finset.sum_sub_distrib] at hh
      exact le_trans (Finset.sum_le_sum fun x h =>
        (show imbalance G U s X x ≤ _ from (ite_eq_left (hsub h)).le)) hh

theorem full_bound (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hx : amp G U b c₅ s X ≠ 0) (hs : s ∈ leaves G) :
    ∑ x ∈ F G s, n G X 0 x ≤ (F G s).card *
      (3*(rhoStarConst d * G.scale U 0 ^ d.toNat)) := by
  have h : ∑ x ∈ corners d L G.q, imbalance G U s X x ≤ 0 := by
    rw [decompose_corners G _ le_rfl]
    exact Finset.sum_nonpos fun a ha => block_balance G hu hb hx hs le_rfl ha (top_read G hs ha)
  have hsub : F G s ⊆ corners d L G.q :=
    (Finset.sdiff_subset).trans (base_corners G).subset
  unfold imbalance at h
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hsub,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  exact sub_nonpos.mp h

end FromZero
