-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstComponent
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {Q : Finset A} {B X Y : Config A} {R : Rule A} {I : Option (Rule A)}
    {dist : A → A → ℝ} {r j : ℕ} {f : Config A → Config A}
    {u : Defect A} {z : A} {κ C K : ℝ}

/-- A move within `Q` permutes the defects on its sites. Summing the
pointwise activity bounds therefore preserves the comparison factor. -/
lemma activeSum_move_le (hu : u.2 ∈ Q) (hz : z ∈ Q)
    (h : ∀ v : Defect A, startActive W (X.image (move u z)) (move u z v) ≤
      K * startActive W X v) :
    activeSum W (X.image (move u z)) (onSites Q) ≤
      K * activeSum W X (onSites Q) := by
  unfold activeSum
  conv_lhs => arg 1; rw [← move_onSites hu hz]
  rw [Finset.sum_image (move_injective u z).injOn,Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => h v

/-- Pointwise domination of the initial activity under each allowed
move gives a two-sided comparison along a track. -/
lemma Tracks.activeSum_comparable (hd : ∀ a b, dist a b = dist b a)
    (hk : 0 ≤ K)
    (h : ∀ (X : Config A) (u : Defect A) (z : A), allowed X →
      nearMove dist r X u z →
      ∀ v : Defect A, startActive W (X.image (move u z)) (move u z v) ≤
        K * startActive W X v)
    (hf : Tracks Q B dist r X Y j f) (ha : allowed X) :
    Comparable (K^j) (activeSum W X (onSites Q)) (activeSum W Y (onSites Q)) := by
  induction hf with
  | refl => simp [Comparable]
  | @step X Y j f u z hu hz hm _ _ _ ih =>
    have hA := (allowed_image_move u z).mpr ha
    have h₁ := activeSum_move_le (u := u) hu hz (h X u z ha hm)
    have h₂ := activeSum_move_le (u := (u.1,z)) (z := u.2) hz hu
      (h _ (u.1,z) u.2 hA (nearMove_symm hd hm))
    rw [move_swap,image_move_involutive] at h₂
    exact compose_comp hk ⟨h₂,h₁⟩ (ih hA)

/-- Uniform comparison of the initial active sum along a track.
The domination of the started law applies directly to each contact
indicator, with one factor per move. -/
theorem active_move (d : Dim) (r : ℕ) {C₁ : ℝ} (hc : 0 < C₁) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
    s.good d.toNat r (distance (d := d)) C₁ κ →
    ∀ (Q : Finset (V d L)) (B X Y : Config (V d L)) (j : ℕ) f,
    Tracks Q B (distance (d := d)) r X Y j f → allowed X →
    let W := law (d := d) s
    Comparable (K^j) (activeSum W X (onSites Q)) (activeSum W Y (onSites Q)) := by
  obtain ⟨K,hK,hdom⟩ := started_dom d r hc
  refine ⟨K,hK,?_⟩
  intro L inst s κ hs Q B X Y j f hf ha W
  refine Tracks.activeSum_comparable (W := W) distance_comm
    (zero_le_one.trans hK) ?_ hf ha
  intro T u z hT hm v
  have ht := hdom L s κ hs T u z hT hm
    (fun p q S => ind (touch (move u z v) S p q))
    (fun _ _ _ => ind_nonnegative _)
  simp only [move_touch] at ht
  exact ht

end FromZero.Match
