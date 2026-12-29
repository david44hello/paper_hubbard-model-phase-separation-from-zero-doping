-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FirstComponent
public import FromZero.PairCut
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

def markSum (W : Weights A) (X : Config A) (Q : Finset A) :=
  ∑ x ∈ Q, markProb W X x

lemma mark_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (x : A) : markProb W X x ∈ Set.Icc (0:ℝ) 1 := by
  apply mean_mem_Icc_valid W hw hs ha false
  intro π _
  unfold ind
  split <;> simp

lemma sum_mark_unit (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (Q : Finset A) :
    markSum W X Q ∈ Set.Icc (0:ℝ) Q.card := by
  refine ⟨Finset.sum_nonneg fun x _ => (mark_unit hw hs ha x).1,?_⟩
  simpa only [markSum,Finset.sum_const,nsmul_eq_mul,mul_one] using
    Finset.sum_le_sum (s := Q) (fun x _ => (mark_unit hw hs ha x).2)

lemma activeSum_nonneg (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (B : Config A) : 0 ≤ activeSum W X B :=
  Finset.sum_nonneg fun u _ => (charge_positive hw hs ha u).1

lemma active_le_meet (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (B : Config A) :
    activeSum W X B ≤ B.card * meetAfter W X B := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun u hu => ?_
  apply started_mono hw hs ha
  intro π _ S _ τ _
  exact ind_mono fun ht hd => Finset.disjoint_left.mp hd ht.1 hu

lemma meet_le_one (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    (ha : allowed X) (B : Config A) : meetAfter W X B ≤ 1 := by
  rw [meetAfter,started_config_eq_future_one hw hs ha (fun T => ind (¬Disjoint T B))]
  conv_rhs => rw [← startMean_const W (partition_pos W hw hs ha false) 1]
  apply start_rule_mono hw hs ha
  intro S hS
  exact (future_unit hw hs hS 1 (fun T => ind (¬Disjoint T B))
    (fun _ _ => by unfold ind; split <;> simp)).2

omit [Fintype A] in
lemma moveSite_on_Q (hu : u.2 ∈ Q) (hz : z ∈ Q) (b : Bool) :
    Q.image (moveSite u z b) = Q := by
  have he := move_onSites hu hz
  ext x
  have he' := congrArg (fun D : Config A => (b,x) ∈ D) he
  simp only [mem_image_move,mem_onSites] at he'
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    subst x
    apply Eq.mp he'
    change moveSite u z b (moveSite u z b y) ∈ Q
    rw [moveSite_involutive u z b y]
    exact hy
  intro hx
  exact Finset.mem_image.mpr ⟨moveSite u z b x,Eq.mpr he' hx,moveSite_involutive u z b x⟩

end FromZero.Match

namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical
variable {d : Dim} {L r j : ℕ} [NeZero L] {s : Seeds (V d L)}
    {Q : Finset (V d L)} {B X Y : Config (V d L)} {f : Config (V d L) → Config (V d L)}
    {u : Defect (V d L)} {z : V d L} {κ C C₁ K Δ : ℝ}

theorem markSum_move (hs : s.bounded) (ha : allowed X)
    (hm : nearMove (distance (d := d)) r X u z) (hu : u.2 ∈ Q) (hz : z ∈ Q) :
    let W := law (d := d) s
    Comparable (moveConst d r ^ 2) (markSum W X Q) (markSum W (X.image (move u z)) Q) := by
  intro W
  have he := moveSite_on_Q hu hz false
  have he' : markSum W (X.image (move u z)) Q =
      ∑ x ∈ Q, markProb W (X.image (move u z)) (moveSite u z false x) := by
    rw [← Finset.sum_image (moveSite_injective u z false).injOn,he]
    rfl
  rw [he',markSum,Comparable,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun x _ => (markProb_move_comparable hs ha hm x).1,
    Finset.sum_le_sum fun x _ => (markProb_move_comparable hs ha hm x).2⟩

theorem Tracks.marks (hs : s.bounded) (ha : allowed X)
    (hf : Tracks Q B (distance (d := d)) r X Y j f) :
    let W := law (d := d) s
    Comparable ((moveConst d r ^ 2)^j) (markSum W X Q) (markSum W Y Q) := by
  induction hf with
  | refl => simp [Comparable]
  | step u z hu hz hm _ _ _ ih =>
    exact compose_comp (sq_nonneg _) (markSum_move hs ha hm hu hz)
      (ih ((allowed_image_move u z).mpr ha))

end FromZero.Match
