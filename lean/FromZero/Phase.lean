-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Tracks
public import FromZero.StepProof
public import FromZero.TwoDom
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

/-- `none` represents the seed distribution. Subsequent stages carry their rule. -/
def admissible (X : Config A) : Option (Rule A) → Prop
  | none => True
  | some R => R.valid X

def pushRule (f : Config A → Config A) (I : Option (Rule A)) := I.map (mapped f)

def phaseProb (W : Weights A) (X : Config A) : Option (Rule A) → Config A → ℝ
  | none => startProb W X
  | some R => stepProb W X R

def phasePrice (W : Weights A) (κ : ℝ) (X : Config A) : Option (Rule A) → Defect A → ℝ
  | none => penaltyStart W X κ
  | some R => active W X R

def phaseHit (W : Weights A) (X B : Config A) : Option (Rule A) → ℝ
  | none => meetAfter W X B
  | some R => twoStep W X R (fun _ _ _ _ T => ind (¬Disjoint T B))

def priceAt (W : Weights A) (κ : ℝ) (X : Config A) (Q : Finset A) (I : Option (Rule A)) :=
  ∑ v ∈ onSites Q, phasePrice W κ X I v

omit [Fintype A] [DecidableEq A] in
lemma push_comp (f g : Config A → Config A) (I : Option (Rule A)) :
    pushRule (fun S => f (g S)) I = pushRule f (pushRule g I) := by cases I <;> rfl

omit [Fintype A] [DecidableEq A] in
lemma push_id (I : Option (Rule A)) : pushRule id I = I := by cases I <;> rfl

lemma phase_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (hi : admissible X I) :
    UnitLaw X.powerset (phaseProb W X I) := by
  cases I
  · exact first_unit hw hs ha
  exact step_unit hw hs hi

lemma phase_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (κ : ℝ) (I : Option (Rule A)) (u : Defect A) :
    0 ≤ phasePrice W κ X I u := by
  cases I
  · exact penaltyStart_nonnegative hw hs ha _ _
  exact active_nonnegative hw hs _ _ _

lemma price_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (κ : ℝ) (I : Option (Rule A)) (Q : Finset A) :
    0 ≤ priceAt W κ X Q I := Finset.sum_nonneg fun _ _ => phase_nonneg hw hs ha _ _ _

lemma phaseHit_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (B : Config A) (I : Option (Rule A)) : 0 ≤ phaseHit W X B I := by
  cases I
  · exact meetAfter_nonnegative hw hs ha _
  exact twoStep_nonnegative hw hs _ _ _ (fun _ _ _ _ _ => ind_nonnegative _)

lemma admissible_move (hi : admissible X I) (u : Defect A) (z : A) :
    admissible (X.image (move u z)) (pushRule (fun S => S.image (move u z)) I) := by
  cases I
  · trivial
  exact move_rule_valid hi u z

lemma admissible_add (hi : admissible X I) (hb : addition dist r X B) :
    admissible (X ∪ B) I := by
  cases I
  · trivial
  exact rule_added hi hb.1 hb.2.2.1

lemma Tracks.admissible_end (h : Tracks Q B dist r X Y j f)
    (ha : allowed X) (hi : admissible X I) :
    allowed Y ∧ admissible Y (pushRule f I) := by
  induction h generalizing I with
  | refl => rw [push_id]; exact ⟨ha,hi⟩
  | step u z _ _ _ _ _ _ ih =>
    rw [push_comp _ (fun S => S.image (move u z))]
    exact ih ((allowed_image_move u z).mpr ha) (admissible_move hi u z)

lemma phase_loss_move (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (hc : 0 < C) (hl : StepBound W dist r κ C X) (ha : allowed X)
    (hi : admissible X I) (hm : nearMove dist r X u z) (hu : u.2 ∈ Q) :
    let g := fun S : Config A => S.image (move u z)
    loss X g (phaseProb W X I) (phaseProb W (g X) (pushRule g I)) ≤
      C * priceAt W κ X Q I := by
  intro g
  have hp : phasePrice W κ X I u ≤ priceAt W κ X Q I :=
    Finset.single_le_sum (fun v _ => phase_nonneg hw hs ha κ I v) (mem_onSites.mpr hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hc.le)
  cases I with
  | none => exact (hl.1 _ _ hm).1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)
  | some R =>
    exact ((hl.1 _ _ hm).2 R hi).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)

lemma phase_loss_add (hl : StepBound W dist r κ C X) (hi : admissible X I)
    (hb : addition dist r X B) :
    loss X id (phaseProb W X I) (phaseProb W (X ∪ B) I) ≤ C * phaseHit W (X ∪ B) B I := by
  cases I with
  | none => exact (hl.2 B hb).1
  | some R => exact (hl.2 B hb).2 R hi

end FromZero.Match
