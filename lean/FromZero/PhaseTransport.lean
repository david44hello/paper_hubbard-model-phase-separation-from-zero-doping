-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Phase
public import FromZero.StartDom
public import FromZero.MarkDom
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

def Transfers (W : Weights A) (dist : A → A → ℝ) (r : ℕ) (κ K : ℝ) :=
  ∀ X : Config A, allowed X → ∀ I : Option (Rule A), admissible X I →
    ∀ (u : Defect A) (z : A), nearMove dist r X u z →
    let g := fun S : Config A => S.image (move u z)
    (∀ v, phasePrice W κ (g X) (pushRule g I) (move u z v) ≤ K * phasePrice W κ X I v) ∧
    (∀ B : Config A, u ∉ B → (u.1,z) ∉ B →
      phaseHit W (g X) B (pushRule g I) ≤ K * phaseHit W X B I)

omit [Fintype A] in
lemma disjoint_moved {S : Config A} (hs : u ∉ B) (ht : (u.1,z) ∉ B) :
    Disjoint (S.image (move u z)) B ↔ Disjoint S B := by
  rw [Finset.disjoint_right,Finset.disjoint_right]
  constructor
  · intro h v hv
    have eq := move_fixed_of_ne (u := u) (z := z) (v := v)
      (fun he => hs (he ▸ hv)) (fun he => ht (he ▸ hv))
    simpa only [mem_image_move,eq] using h hv
  intro h v hv
  rw [mem_image_move,move_fixed_of_ne (u := u) (z := z) (v := v) (fun he => hs (he ▸ hv)) (fun he => ht (he ▸ hv))]
  exact h hv

theorem transfers (d : Dim) (r : ℕ) {C₁ : ℝ} (hc : 0 < C₁) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
      s.good d.toNat r (distance (d := d)) C₁ κ →
      Transfers (law (d := d) s) (distance (d := d)) r κ K := by
  obtain ⟨H,hH,hinit⟩ := started_dom d r hc
  obtain ⟨J,hJ,hmark⟩ := moved_mark_dom d r hc
  obtain ⟨D,hD,hstep⟩ := two_dom d r
  let K := max (max H J) D
  have h₁ : H ≤ K := (le_max_left H J).trans (le_max_left _ _)
  have h₂ : J ≤ K := (le_max_right H J).trans (le_max_left _ _)
  have h₃ : D ≤ K := le_max_right _ _
  refine ⟨K,hH.trans h₁,?_⟩
  intro L inst s κ hs X ha I hi u z hm g
  let W := law (d := d) s
  have hw : ∀ x y, 0 < W.w x y :=
    kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg
  cases I with
  | none =>
    have h := hinit L s κ hs X u z ha hm
    constructor
    · rintro ⟨b,x⟩
      rw [phasePrice,pushRule,Option.map_none,phasePrice,penaltyStart,penaltyStart,mul_add]
      refine add_le_add ?_ ?_
      · have ht := h (fun p q T => ind (touch (move u z (b,x)) T p q))
          (fun _ _ _ => ind_nonnegative _)
        simp only [move_touch] at ht
        refine ht.trans (mul_le_mul_of_nonneg_right h₁ ?_)
        exact (charge_positive hw hs.1 ha (b,x)).1
      cases b
      · change κ^2 * s.single (moveSite u z false x) * markProb W (g X) (moveSite u z false x) ≤
          K * (κ^2 * s.single x * markProb W X x)
        rw [mul_assoc,mul_assoc (κ^2),mul_left_comm K]
        exact mul_le_mul_of_nonneg_left ((hmark L s κ hs X u z ha hm x).trans
          (mul_le_mul_of_nonneg_right h₂
            (mul_nonneg (hs.1.1 x).1 (markProb_nonnegative hw hs.1 X x)))) (sq_nonneg _)
      change (0:ℝ) ≤ K * 0
      simp
    intro B hu hz
    have ht := h (fun _ _ T => ind (¬Disjoint T B)) (fun _ _ _ => ind_nonnegative _)
    simp only [disjoint_moved hu hz] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right h₁ (meetAfter_nonnegative hw hs.1 ha B))
  | some R =>
    have h := hstep L s hs.1 X u z hm R hi
    constructor
    · intro v
      have ht := h (fun p q a b T => ind (touch (move u z v) T p q ∨ touch (move u z v) T a b))
        (fun _ _ _ _ _ => ind_nonnegative _)
      simp only [move_touch] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right h₃ (active_nonnegative hw hs.1 X R v))
    intro B hu hz
    have ht := h (fun _ _ _ _ T => ind (¬Disjoint T B)) (fun _ _ _ _ _ => ind_nonnegative _)
    simp only [disjoint_moved hu hz] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right h₃ (phaseHit_nonneg hw hs.1 ha B (some R)))

end FromZero.Match
