-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PhaseTransport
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

lemma Transfers.step (h : Transfers W dist r κ K) (ha : allowed X) (hi : admissible X I)
    (hu : u.2 ∈ Q) (hz : z ∈ Q) (hm : nearMove dist r X u z)
    (hs : u ∉ B) (ht : (u.1,z) ∉ B) :
    let g := fun S : Config A => S.image (move u z)
    priceAt W κ (g X) Q (pushRule g I) ≤ K * priceAt W κ X Q I ∧
    phaseHit W (g X) B (pushRule g I) ≤ K * phaseHit W X B I := by
  intro g
  obtain ⟨h₁,h₂⟩ := h X ha I hi u z hm
  refine ⟨?_,h₂ B hs ht⟩
  unfold priceAt
  conv_lhs => arg 1; rw [← move_onSites hu hz]
  rw [Finset.sum_image (move_injective u z).injOn,Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => h₁ v

omit [Fintype A] in
lemma push_reverse (u : Defect A) (z : A) (I : Option (Rule A)) :
    pushRule (fun S => S.image (move (u.1,z) u.2)) (pushRule (fun S => S.image (move u z)) I) = I := by
  cases I with
  | none => rfl
  | some R => exact congrArg some (move_rule_cancel R u z)

lemma compose_comp {a b c : ℝ} (hk : 0 ≤ K) (h : Comparable K a b)
    (h' : Comparable (K^j) b c) : Comparable (K^(j+1)) a c := by
  constructor
  · rw [pow_succ',mul_assoc]
    exact h.1.trans (mul_le_mul_of_nonneg_left h'.1 hk)
  rw [pow_succ,mul_assoc]
  exact h'.2.trans (mul_le_mul_of_nonneg_left h.2 (pow_nonneg hk _))

theorem Tracks.costs (hd : ∀ a b, dist a b = dist b a)
    (hk : 1 ≤ K) (h : Transfers W dist r κ K)
    (hf : Tracks Q B dist r X Y j f) (ha : allowed X) (hi : admissible X I) :
    Comparable (K^j) (priceAt W κ X Q I) (priceAt W κ Y Q (pushRule f I)) ∧
    Comparable (K^j) (phaseHit W X B I) (phaseHit W Y B (pushRule f I)) := by
  induction hf generalizing I with
  | refl => simp [push_id,Comparable]
  | @step X Y j f u z hu hz hm hs ht _ ih =>
    have hA := (allowed_image_move u z).mpr ha
    have hI := admissible_move hi u z
    obtain ⟨h₁,h₂⟩ := h.step ha hi hu hz hm hs ht
    have hev := h.step hA hI (u := (u.1,z)) hz hu (nearMove_symm hd hm) ht hs
    dsimp only at hev
    rw [push_reverse,move_swap,image_move_involutive] at hev
    obtain ⟨p,q⟩ := ih hA hI
    rw [push_comp f (fun S => S.image (move u z))]
    exact ⟨compose_comp (zero_le_one.trans hk) ⟨hev.1,h₁⟩ p,
      compose_comp (zero_le_one.trans hk) ⟨hev.2,h₂⟩ q⟩

omit [Fintype A] [DecidableEq A] in
lemma loss_chain {Z : Config A} {g : Config A → Config A} {p q s : Config A → ℝ}
    (hp : UnitLaw X.powerset p) (hq : UnitLaw Y.powerset q) (hs : UnitLaw Z.powerset s)
    (hf : Aligns X Y f) (hg : Aligns Y Z g) :
    loss X (fun T => g (f T)) p s ≤ 2 * loss X f p q + 2 * loss Y g q s :=
  affLoss_triangle_injOn (f := f) (r := fun S => s (g S)) hp hq
    (fun i hi => hs.1 _ (hg.2.1 i hi)) (hs.subsum hg.2.1 hg.2.2) hf.2.1 hf.2.2

omit [Fintype A] [DecidableEq A] in
lemma self_loss {p : Config A → ℝ} (hp : UnitLaw X.powerset p) :
    loss X id p p = 0 := by
  unfold loss
  have h : (∑ T ∈ X.powerset, Real.sqrt (p T * p (id T))) = ∑ T ∈ X.powerset, p T :=
    Finset.sum_congr rfl fun T hT => Real.sqrt_mul_self (hp.1 T hT)
  rw [h,hp.2,sub_self]

end FromZero.Match
