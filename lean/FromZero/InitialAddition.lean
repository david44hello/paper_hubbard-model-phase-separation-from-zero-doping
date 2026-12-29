-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedAverage
public import FromZero.InitialTest
public import FromZero.AddRatio
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
    {X B : Config A} {W : Weights A} {K : ℝ} {w : Pairs A → ℝ} {π ρ β : Pairs A}

theorem dropMean_swap (W : Weights A) (B : Config A) (g : Config A → ℝ)
    (π ρ : Pairs A) (hπ : Valid X π) (hρ : Valid X ρ) :
    dropMean W X B g (focus (B ∩ X) π ρ) (focus (B ∩ X) ρ π) = dropMean W X B g π ρ := by
  obtain ⟨he,hc,hc',ho⟩ := focus_sets W (B := B ∩ X) Finset.inter_subset_right hπ hρ
  have hp := (focus_law W false (B := B ∩ X) Finset.inter_subset_right hπ hρ).1
  unfold dropMean
  rw [he,seedAvg_outside W hp hc',seedAvg_outside W hπ hc,ho]

lemma seedAvg_extra (W : Weights A) (hd : Disjoint X B) (hπ : Valid X π)
    (hv : Valid B β) (g : Config A → ℝ) :
    seedAvg W (X ∪ B) (β ∪ π) (fun S => g (S \ B)) = seedAvg W X π g := by
  have he : (X ∪ B) \ B = X := Finset.union_sdiff_cancel_right hd
  have hv' : Valid ((X ∪ B) ∩ B) β := by
    rw [Finset.inter_eq_right.mpr Finset.subset_union_right]
    exact hv
  have ho : Valid ((X ∪ B) \ B) π := by rw [he]; exact hπ
  obtain ⟨h,_,ho'⟩ := valid_combine hv' ho
  have hc : ClosedOn B (β ∪ π) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨hx,hy⟩ := cluster_pair_ends hv hp
      exact iff_of_true hx hy
    obtain ⟨hx,hy⟩ := cluster_pair_ends hπ hp
    exact iff_of_false (Finset.disjoint_left.mp hd hx) (Finset.disjoint_left.mp hd hy)
  rw [seedAvg_outside W h hc,ho',he]

lemma seed_add_difference (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hd : Disjoint X B) (hb : (holes B).card = (doubles B).card)
    (hv : Valid B β) (hr : LocalRatio W (X ∪ B) B false K w)
    (he : ∀ f : Pairs A → ℝ, mean W X false (fun π => f (β ∪ π)) =
      mean W (X ∪ B) false (fun τ => w τ * f τ))
    (g : Config A → ℝ) (hg : ∀ S, g S ∈ Set.Icc (0:ℝ) 1) :
    startMean W X (fun _ S => g S) - startMean W (X ∪ B) (fun _ S => g (S \ B)) ≤
      2*K * meetAfter W (X ∪ B) B := by
  have hf : startMean W X (fun _ S => g S) =
      mean W (X ∪ B) false (fun τ => w τ * seedAvg W (X ∪ B) τ (fun S => g (S \ B))) := by
    rw [start_as_mean,← he (fun τ => seedAvg W (X ∪ B) τ (fun S => g (S \ B)))]
    exact mean_congr_valid W X false fun π hπ => (seedAvg_extra W hd hπ hv g).symm
  have hneg (S : Config A) : |(-1:ℝ)*g (S \ B)| ≤ 1 := by
    rw [neg_one_mul,abs_neg,abs_of_nonneg (hg _).1]
    exact (hg _).2
  have hdet : detects (X ∪ B) B false w := fun _ _ _ _ _ h => by contradiction
  have h := seed_ratio_bound hw hs (allowed_union ha hd hb) hr hdet
    (fun S => (-1:ℝ)*g (S \ B)) hneg (dropMean_swap W B _)
  rw [start_linear,seedSignal_add] at h
  have he' (τ : Pairs A) :
      w τ * seedAvg W (X ∪ B) τ (fun S => (-1:ℝ)*g (S \ B)) =
      -1 * (w τ * seedAvg W (X ∪ B) τ (fun S => g (S \ B))) := by
    rw [seedAvg_mul,mul_left_comm]
  simp_rw [he'] at h
  rw [mean_pull,← hf,neg_one_mul,neg_one_mul,neg_sub_neg] at h
  exact h

theorem start_add_loss (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) {dist : A → A → ℝ} {r : ℕ}
    (hk : 0 < K) (hl : LocalBound W dist r K X) (hb : addition dist r X B) :
    loss X id (startProb W X) (startProb W (X ∪ B)) ≤
      (2*K+1) * meetAfter W (X ∪ B) B := by
  obtain ⟨β,hβ⟩ := exists_matching (X := B) hb.2.2.1.symm.le
  have hp := ((hl.2 B hb).2 false).2 β hβ
  have hv : Valid B β := (Finset.mem_filter.mp hβ).2
  have ha' := allowed_union ha hb.1 hb.2.2.1
  obtain ⟨w,hr,he⟩ := add_ratio hw hs ha hb.1 hb.2.2.1 hv hk hp.1
  refine affinity_loss_le id (startProb_nonneg hw hs ha) (startProb_nonneg hw hs ha')
    (startProb_total hw hs ha) ?_
  intro g hg
  dsimp only [id]
  rw [sum_trim (show X ⊆ X ∪ B from Finset.subset_union_left) (startProb W (X ∪ B)) g,
    startProb_sum,startProb_sum]
  linarith only [seed_add_difference hw hs ha hb.1 hb.2.2.1 hv hr he g hg,
    trim_initial (X := X) (B := B) hw hs ha' g hg]

end FromZero.Match
