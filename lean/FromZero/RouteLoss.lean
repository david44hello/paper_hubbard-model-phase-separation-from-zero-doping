-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TrackCosts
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

lemma route_induction_step {a b x y : ℝ} (hc : 0 < C) (hk : 1 ≤ K)
    (hx : 0 ≤ x) (hy : y ≤ K*x)
    (ha : a ≤ C*x) (hb : b ≤ (4*K)^j*C*y) :
    2*a+2*b ≤ (4*K)^(j+1)*C*x := by
  have hm : 1 ≤ (4*K)^j*K :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hk
  have hh := mul_le_mul_of_nonneg_right hm (mul_nonneg hc.le hx)
  have hh' := hb.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [pow_succ]
  linarith only [hh,hh',ha]

theorem Tracks.loss_left (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hc : 0 < C) (hl : ∀ X, allowed X → StepBound W dist r κ C X)
    (hk : 1 ≤ K) (h : Transfers W dist r κ K)
    (hf : Tracks Q B dist r X Y j f) (ha : allowed X) (hi : admissible X I) :
    loss X f (phaseProb W X I) (phaseProb W Y (pushRule f I)) ≤
      (4*K)^j*C*priceAt W κ X Q I := by
  induction hf generalizing I with
  | refl =>
    rw [push_id,self_loss (phase_unit hw hs ha hi)]
    exact mul_nonneg (by positivity) (price_nonneg hw hs ha _ _ _)
  | @step X Y j f u z hu hz hm hv ht hv' ih =>
    have hA := (allowed_image_move u z).mpr ha
    have hI := admissible_move hi u z
    obtain ⟨hY,hend⟩ := hv'.admissible_end hA hI
    rw [push_comp f (fun S => S.image (move u z))]
    refine (prepend_move (phase_unit hw hs ha hi) (phase_unit hw hs hA hI)
      (phase_unit hw hs hY hend) hv'.aligns).trans ?_
    exact route_induction_step hc hk (price_nonneg hw hs ha κ I Q)
      (h.step ha hi hu hz hm hv ht).1
      (phase_loss_move hw hs hc (hl X ha) ha hi hm hu) (ih hA hI)

def routeFactor (K C : ℝ) (r : ℕ) := (4*K)^(2*r)*C*K^(2*r)

lemma route_coeff (hK : 1 ≤ K) (hC : 0 < C) (hj : j ≤ 2*r) :
    (4*K)^j*C ≤ routeFactor K C r ∧ C*K^j ≤ routeFactor K C r ∧
    (4*K)^j*C*K^j ≤ routeFactor K C r := by
  have h₀ : 1 ≤ 4*K := by linarith
  have h₁ := pow_le_pow_right₀ h₀ hj
  have h₂ := pow_le_pow_right₀ hK hj
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_right h₁ hC.le) h₂
    (by positivity) (by positivity)
  exact ⟨(le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK)).trans h₃,
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC.le (one_le_pow₀ h₀))
      (by positivity)).trans h₃,h₃⟩

theorem Tracks.loss_both (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hd : ∀ a b, dist a b = dist b a)
    (hc : 0 < C) (hl : ∀ X, allowed X → StepBound W dist r κ C X)
    (hk : 1 ≤ K) (h : Transfers W dist r κ K)
    (hf : Tracks Q B dist r X Y j f) (hj : j ≤ 2*r)
    (ha : allowed X) (hi : admissible X I) :
    let l := loss X f (phaseProb W X I) (phaseProb W Y (pushRule f I))
    l ≤ routeFactor K C r * priceAt W κ X Q I ∧
    l ≤ routeFactor K C r * priceAt W κ Y Q (pushRule f I) := by
  intro l
  obtain ⟨h₁,_,h₃⟩ := route_coeff hk hc hj
  have hL := hf.loss_left hw hs hc hl hk h ha hi
  refine ⟨hL.trans (mul_le_mul_of_nonneg_right h₁ (price_nonneg hw hs ha _ _ _)),?_⟩
  have he := (hf.costs hd hk h ha hi).1.1
  refine hL.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃
    (price_nonneg hw hs (hf.admissible_end ha hi).1 _ _ _)

end FromZero.Match
