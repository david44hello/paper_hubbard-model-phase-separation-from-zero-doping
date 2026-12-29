-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Partition
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

/-! ## Independent choices on a finite set -/

section Bernoulli

variable {ι : Type} [DecidableEq ι]

/-- The product weights on the powerset have total mass one. -/
theorem bernoulli_sum (f : ι → ℝ) (D : Finset ι) :
    (∑ B ∈ D.powerset, bernoulli f D B) = 1 := by
  calc
    _ = ∏ x ∈ D, (f x + (1 - f x)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun B hB => ?_
      have he : (D.filter fun x => x ∉ B) = D \ B := by
        ext x
        simp
      rw [bernoulli,Finset.prod_ite,Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hB),he]
    _ = 1 := Finset.prod_eq_one fun x _ => by ring

/-- Forcing one coordinate to be present leaves the product on the
remaining coordinates unchanged. This also covers zero seed rates. -/
theorem bernoulli_marginal (f : ι → ℝ) {D : Finset ι} {x : ι} (hx : x ∈ D) :
    (∑ B ∈ D.powerset, if x ∈ B then bernoulli f D B else 0) = f x := by
  let g : ι → ℝ := fun y => if y = x then 1 else f y
  have he (B : Finset ι) :
      bernoulli g (D.erase x) B = bernoulli f (D.erase x) B := by
    unfold bernoulli
    refine Finset.prod_congr rfl fun y hy => ?_
    simp [g,(Finset.mem_erase.mp hy).1]
  calc
    _ = ∑ B ∈ D.powerset, f x * bernoulli g D B := by
      refine Finset.sum_congr rfl fun B _ => ?_
      have hsplit (u : ι → ℝ) :
          bernoulli u D B =
            (if x ∈ B then u x else 1-u x) * bernoulli u (D.erase x) B :=
        (Finset.mul_prod_erase D
          (fun y => if y ∈ B then u y else 1-u y) hx).symm
      rw [hsplit f,hsplit g,he B]
      by_cases h : x ∈ B <;> simp [h,g]
    _ = f x := by rw [← Finset.mul_sum,bernoulli_sum,mul_one]

/-- The expected number of selected coordinates is the sum of their
individual selection probabilities. -/
theorem bernoulli_card (f : ι → ℝ) (D : Finset ι) :
    (∑ B ∈ D.powerset, bernoulli f D B * (B.card : ℝ)) =
      ∑ x ∈ D, f x := by
  calc
    _ = ∑ B ∈ D.powerset, ∑ x ∈ D,
        if x ∈ B then bernoulli f D B else 0 := by
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hB),
        Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x hx => bernoulli_marginal f hx

lemma bernoulli_nonneg {f : ι → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) (1/2)) (D B : Finset ι) :
    0 ≤ bernoulli f D B := by
  unfold bernoulli
  refine Finset.prod_nonneg fun x _ => ?_
  split
  · exact (hf x).1
  · exact sub_nonneg.mpr ((hf x).2.trans (by norm_num))

end Bernoulli

/-! ## The initial seed configuration -/

variable {A : Type} [Fintype A] [DecidableEq A]
variable (W : Weights A)

lemma holes_seedSet (P : Pairs A) (H : Finset A) :
    holes (seedSet P H) = H ∪ P.image Prod.fst := by
  ext x
  simp [holes,seedSet]

lemma doubles_seedSet (P : Pairs A) (H : Finset A) :
    doubles (seedSet P H) = P.image Prod.snd := by
  ext x
  simp [doubles,seedSet]

/-- Distinct selected pairs of a matching give distinct doublons. -/
lemma doubles_seedSet_card {X : Config A} {π P : Pairs A}
    (hv : Valid X π) (hP : P ⊆ π) (H : Finset A) :
    (doubles (seedSet P H)).card = P.card := by
  have hi : Set.InjOn Prod.snd {p : A × A | p ∈ P} :=
    hv.2.2.1.mono fun _ hp => hP hp
  rw [doubles_seedSet,Finset.card_image_of_injOn hi]

/-- Integrate out the independent choices of single marks. The number
of initial doublons has the law of the number of selected pairs. -/
theorem startMean_doubles_apply (X : Config A) (g : ℕ → ℝ) :
    startMean W X (fun _ S => g (doubles S).card) =
      mean W X false (fun π => ∑ P ∈ π.powerset,
        bernoulli (fun p => W.seed.pair p.1 p.2) π P * g P.card) := by
  unfold startMean mean
  congr 1
  refine Finset.sum_congr rfl fun π hπ =>
    congrArg (weight W X false π * ·) ?_
  have hv : Valid X π := (Finset.mem_filter.mp hπ).2
  refine Finset.sum_congr rfl fun P hP => ?_
  simp_rw [doubles_seedSet_card hv (Finset.mem_powerset.mp hP)]
  rw [← Finset.sum_mul,← Finset.mul_sum,bernoulli_sum,mul_one]

/-- Exact initial gain in Corollary 4.2. The identity is algebraic
and requires no positivity hypothesis on the matching weights. -/
theorem startMean_doubles (X : Config A) :
    startMean W X (fun _ S => ((doubles S).card : ℝ)) =
      mean W X false (fun π => ∑ p ∈ π, W.seed.pair p.1 p.2) := by
  simpa only [bernoulli_card] using
    startMean_doubles_apply W X (fun n => (n : ℝ))

theorem startMean_const {X : Config A} (hz : 0 < partition W X false) (c : ℝ) :
    startMean W X (fun _ _ => c) = c := by
  have he := startMean_doubles_apply W X (fun _ => c)
  simp only [← Finset.sum_mul,bernoulli_sum,one_mul] at he
  exact he.trans (mean_const W hz c)

/-! ## Matchings on the remaining defects -/

/-- Restrict the old matching to the doublons left after deleting S.
It suffices that deleting a matched hole also deletes its partner. -/
lemma allowed_sdiff_of_partner {X S : Config A} {π : Pairs A}
    (hv : Valid X π)
    (h : ∀ p ∈ π, (false,p.1) ∈ S → (true,p.2) ∈ S) :
    allowed (X \ S) := by
  let E := π.filter fun p => (true,p.2) ∉ S
  have hi : Set.InjOn Prod.fst {p : A × A | p ∈ E} :=
    hv.2.2.2.mono fun p hp => (Finset.mem_filter.mp hp).1
  have hd : doubles (X \ S) ⊆ E.image Prod.snd := by
    intro y hy
    obtain ⟨hx,hs⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).2
    have hy' : y ∈ π.image Prod.snd := by
      rw [hv.1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy'
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hs⟩,rfl⟩
  have hh : E.image Prod.fst ⊆ holes (X \ S) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨he,hn⟩ := Finset.mem_filter.mp hp
    have hx' := hv.2.1 (Finset.mem_image_of_mem Prod.fst he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx').2,
        fun hu => hn (h p he hu)⟩⟩
  have hc := Finset.card_le_card hh
  rw [Finset.card_image_of_injOn hi] at hc
  exact (Finset.card_le_card hd).trans (Finset.card_image_le.trans hc)

/-- Selected single marks cannot remove the hole of an unselected pair. -/
lemma allowed_sdiff_seedSet {X : Config A} {π P : Pairs A} {H : Finset A}
    (hv : Valid X π) (hP : P ⊆ π) (hH : H ⊆ marks X π) :
    allowed (X \ seedSet P H) := by
  refine allowed_sdiff_of_partner hv ?_
  intro p hp h
  have hx : p.1 ∈ holes (seedSet P H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  rw [holes_seedSet] at hx
  rcases Finset.mem_union.mp hx with hm|he
  · exact ((Finset.mem_sdiff.mp (hH hm)).2
      (Finset.mem_image_of_mem Prod.fst hp)).elim
  obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp he
  have hqeq : q = p := hv.2.2.2 (hP hq) hp hqp
  subst q
  have hd : p.2 ∈ doubles (seedSet P H) := by
    rw [doubles_seedSet]
    exact Finset.mem_image_of_mem Prod.snd hq
  exact (Finset.mem_filter.mp hd).2

/-- Growth removes whole components. A path to a matched hole
extends by its matching edge to the corresponding doublon. -/
lemma allowed_sdiff_grow {X S : Config A} {π : Pairs A}
    (hv : Valid (X \ S) π) (V₀ : Config A) (τ : Pairs A) :
    allowed (X \ grow S V₀ π τ) := by
  let U := (S \ V₀).biUnion (component π τ)
  have he : X \ grow S V₀ π τ = (X \ S) \ U := by
    ext u
    simp only [grow,U,Finset.mem_sdiff,Finset.mem_union,not_or,and_assoc]
  rw [he]
  refine allowed_sdiff_of_partner hv ?_
  intro p hp h
  obtain ⟨u,hu,hr⟩ := Finset.mem_biUnion.mp h
  have hedge : linked π τ (false,p.1) (true,p.2) :=
    .inl (.inl ⟨rfl,rfl,hp⟩)
  exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Relation.ReflTransGen.tail
      (Finset.mem_filter.mp hr).2 hedge⟩⟩

/-! ## Bounds for the finite expectations -/

lemma mean_mono_valid (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {X : Config A} (ha : allowed X) (t : Bool) {f g : Pairs A → ℝ}
    (h : ∀ π, Valid X π → f π ≤ g π) :
    mean W X t f ≤ mean W X t g := by
  unfold mean
  refine div_le_div_of_nonneg_right ?_ (partition_pos W hw hs ha t).le
  refine Finset.sum_le_sum fun π hπ => ?_
  exact mul_le_mul_of_nonneg_left (h π (Finset.mem_filter.mp hπ).2)
    (weight_pos W hw hs X t π).le

lemma mean_mem_Icc_valid (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {X : Config A} (ha : allowed X) (t : Bool) {a b : ℝ}
    {f : Pairs A → ℝ} (hf : ∀ π, Valid X π → f π ∈ Set.Icc a b) :
    mean W X t f ∈ Set.Icc a b := by
  have hz := partition_pos W hw hs ha t
  constructor
  · rw [← mean_const W hz a]
    apply mean_mono_valid W hw hs ha t
    exact fun π hπ => (hf π hπ).1
  · rw [← mean_const W hz b]
    apply mean_mono_valid W hw hs ha t
    exact fun π hπ => (hf π hπ).2

/-- Comparison only needs to hold for initial sets whose complement
still admits a matching. -/
lemma startMean_mono_of_allowed (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X)
    {f g : Pairs A → Config A → ℝ}
    (h : ∀ π S, allowed (X \ S) → f π S ≤ g π S) :
    startMean W X f ≤ startMean W X g := by
  unfold startMean
  apply mean_mono_valid W hw hs ha false
  intro π hv
  refine Finset.sum_le_sum fun P hP => Finset.sum_le_sum fun H hH => ?_
  have hrem := allowed_sdiff_seedSet hv
    (Finset.mem_powerset.mp hP) (Finset.mem_powerset.mp hH)
  refine mul_le_mul_of_nonneg_left (h π _ hrem) (mul_nonneg ?_ ?_)
  · apply bernoulli_nonneg
    intro p
    exact hs.2 p.1 p.2
  · apply bernoulli_nonneg
    exact hs.1

lemma startMean_doubles_nonneg (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) :
    0 ≤ startMean W X (fun _ S => ((doubles S).card : ℝ)) := by
  rw [← startMean_const W (partition_pos W hw hs ha false) 0]
  apply startMean_mono_of_allowed W hw hs ha
  exact fun _ _ _ => Nat.cast_nonneg _

private lemma seed_average_mem_Icc {a b c x y : ℝ} (hab : a ≤ b)
    (hx : x ∈ Set.Icc b c) (hy : y ∈ Set.Icc b c) :
    (x+y)/2 ∈ Set.Icc a c := by
  constructor
  · linarith only [hab,hx.1,hy.1]
  · linarith only [hx.2,hy.2]

/-- At every finite horizon the expected doublon count remains between
the current count and the total number of sites. Both choices of the
next rule retain allowed complements. -/
theorem future_doubles_bounds (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (X : Config A) (j : ℕ) (r : Rule A)
    (hS : allowed (X \ r.S)) (hprior : allowed (X \ r.prior)) :
    future W X (fun T => ((doubles T).card : ℝ)) j r ∈
      Set.Icc ((doubles r.S).card : ℝ) (Fintype.card A : ℝ) := by
  induction j generalizing r with
  | zero =>
    rw [future]
    exact ⟨le_rfl,Nat.cast_le.mpr (Finset.card_le_univ _)⟩
  | succ j ih =>
    rw [future,stepMean]
    apply mean_mem_Icc_valid W hw hs hS r.a
    intro π hπ
    apply mean_mem_Icc_valid W hw hs hprior r.b
    intro τ _
    let T := grow r.S r.prior π τ
    have ht : allowed (X \ T) := allowed_sdiff_grow hπ r.prior τ
    have h₁ := ih (r.next T true) ht hprior
    have h₂ := ih (r.next T false) ht hS
    have hsub : doubles r.S ⊆ doubles T := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_filter.mp hx).2⟩
    have hd : ((doubles r.S).card : ℝ) ≤ (doubles T).card :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact seed_average_mem_Icc hd h₁ h₂

theorem startMean_future_doubles_bounds (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) (j : ℕ) :
    startMean W X (fun _ S =>
      future W X (fun T => ((doubles T).card : ℝ)) j (firstRule S)) ∈
      Set.Icc (startMean W X (fun _ S => ((doubles S).card : ℝ)))
        (Fintype.card A : ℝ) := by
  have hf (S : Config A) (h : allowed (X \ S)) :
      future W X (fun T => ((doubles T).card : ℝ)) j (firstRule S) ∈
        Set.Icc ((doubles S).card : ℝ) (Fintype.card A : ℝ) :=
    future_doubles_bounds W hw hs X j (firstRule S) h
      (by simpa [firstRule] using ha)
  constructor
  · apply startMean_mono_of_allowed W hw hs ha
    exact fun _ S h => (hf S h).1
  · rw [← startMean_const W (partition_pos W hw hs ha false)
      (Fintype.card A : ℝ)]
    apply startMean_mono_of_allowed W hw hs ha
    exact fun _ S h => (hf S h).2

/-! ## The geometric stopping rule -/

lemma stopped_weights_hasSum :
    HasSum (fun j : ℕ => (1/2:ℝ)^(j+1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (1/2:ℝ)
  rw [show (1-(1/2:ℝ))⁻¹ * (1/2) = 1 by norm_num] at h
  simpa only [pow_succ] using h

/-- The uniform bound on future counts gives a summable geometric
majorant for the series defining `stopped`. -/
theorem stopped_summable (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) :
    Summable (fun j : ℕ => (1/2:ℝ)^(j+1) * startMean W X (fun _ S =>
      future W X (fun T => ((doubles T).card : ℝ)) j (firstRule S))) := by
  have hn := startMean_doubles_nonneg W hw hs ha
  have hb := startMean_future_doubles_bounds W hw hs ha
  refine Summable.of_nonneg_of_le ?_ ?_
    (stopped_weights_hasSum.summable.mul_right (Fintype.card A : ℝ))
  · intro j
    exact mul_nonneg (by positivity) (hn.trans (hb j).1)
  · intro j
    exact mul_le_mul_of_nonneg_left (hb j).2 (by positivity)

/-- Every stopping time retains all the initial doublons. Summing the
normalized geometric weights therefore retains their full expectation. -/
theorem startMean_doubles_le_stopped (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) :
    startMean W X (fun _ S => ((doubles S).card : ℝ)) ≤ stopped W X := by
  have hm := stopped_weights_hasSum.mul_right
    (startMean W X (fun _ S => ((doubles S).card : ℝ)))
  rw [one_mul] at hm
  refine hm.tsum_eq.symm.le.trans ?_
  unfold stopped
  refine hm.summable.tsum_le_tsum ?_ (stopped_summable W hw hs ha)
  intro j
  exact mul_le_mul_of_nonneg_left
    (startMean_future_doubles_bounds W hw hs ha j).1 (by positivity)

/-- The pair-seed term of Corollary 4.2 holds by itself with
coefficient one. -/
theorem pair_seed_gain (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X) :
    mean W X false (fun π => ∑ p ∈ π, W.seed.pair p.1 p.2) ≤
      stopped W X := by
  rw [← startMean_doubles W X]
  exact startMean_doubles_le_stopped W hw hs ha

theorem pair_seed_gain_scaled (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) {X : Config A} (ha : allowed X)
    {c : ℝ} (hc : c ≤ 1) :
    c * mean W X false (fun π => ∑ p ∈ π, W.seed.pair p.1 p.2) ≤
      stopped W X := by
  rw [← startMean_doubles W X]
  exact (mul_le_of_le_one_left (startMean_doubles_nonneg W hw hs ha) hc).trans
    (startMean_doubles_le_stopped W hw hs ha)

/-- Specialization to the torus law used in the cleaning estimate. -/
theorem torus_pair_seed_gain {d : Dim} {L : ℕ} [NeZero L]
    {s : Seeds (V d L)} (hs : s.bounded)
    {X : Config (V d L)} (ha : allowed X) :
    mean (law (d := d) s) X false (fun π => ∑ p ∈ π, s.pair p.1 p.2) ≤
      stopped (law (d := d) s) X :=
  pair_seed_gain (law (d := d) s)
    (kernel_pos (n := d.toNat) (dist := distance (d := d))
      (fun _ _ => Real.sqrt_nonneg _)) hs ha

end Match

end FromZero
