-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedGain
public import FromZero.PathStructure
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace Match

variable {A : Type} [Fintype A] [DecidableEq A]

/-! ## Splitting a matching at its selected defects -/

section Restriction

variable {X S : Config A} {π P R : Pairs A} {H : Finset A}

private lemma seed_hole_mem {x : A} :
    (false,x) ∈ X ↔ x ∈ holes X := by
  simp [holes]

private lemma seed_double_mem {x : A} :
    (true,x) ∈ X ↔ x ∈ doubles X := by
  simp [doubles]

private lemma seed_pair_ends (hπ : Valid X π) {p : A × A} (hp : p ∈ π) :
    (false,p.1) ∈ X ∧ (true,p.2) ∈ X := by
  rw [seed_hole_mem,seed_double_mem,← hπ.1]
  exact ⟨hπ.2.1 (Finset.mem_image_of_mem Prod.fst hp),
    Finset.mem_image_of_mem Prod.snd hp⟩

/-- A matching and all its marks recover the underlying configuration. -/
lemma seedSet_marks (hP : Valid S P) :
    seedSet P (marks S P) = S := by
  apply Finset.ext
  rintro ⟨b,x⟩
  cases b
  · simp only [seed_hole_mem,holes_seedSet,marks,
      Finset.sdiff_union_of_subset hP.2.1]
  · simp only [seed_double_mem,doubles_seedSet,hP.1]

lemma seedSet_subset (hπ : Valid X π) (hP : P ⊆ π)
    (hH : H ⊆ marks X π) :
    seedSet P H ⊆ X := by
  rintro ⟨b,x⟩ hx
  cases b
  · rw [seed_hole_mem,holes_seedSet,Finset.mem_union] at hx
    rw [seed_hole_mem]
    rcases hx with hx|hx
    · exact (Finset.mem_sdiff.mp (hH hx)).1
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact hπ.2.1 (Finset.mem_image_of_mem Prod.fst (hP hp))
  · rw [seed_double_mem,doubles_seedSet] at hx
    rw [seed_double_mem,← hπ.1]
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem Prod.snd (hP hp)

/-- The selected pairs form a matching on the seed configuration. -/
lemma valid_seedSet (hπ : Valid X π) (hP : P ⊆ π) (H : Finset A) :
    Valid (seedSet P H) P := by
  refine ⟨(doubles_seedSet P H).symm,?_,
    hπ.2.2.1.mono (fun _ hp => hP hp),
    hπ.2.2.2.mono (fun _ hp => hP hp)⟩
  rw [holes_seedSet]
  exact Finset.subset_union_right

/-- The single seeds are exactly the marks of the selected matching. -/
lemma marks_seedSet (hP : P ⊆ π) (hH : H ⊆ marks X π) :
    marks (seedSet P H) P = H := by
  rw [marks,holes_seedSet]
  apply Finset.union_sdiff_cancel_right
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_sdiff.mp (hH hx)).2
    (Finset.mem_image_of_mem Prod.fst (hP hp))

/-- Both endpoints of an edge are selected exactly when the edge is
selected. Injectivity in both coordinates is used here. -/
lemma seedSet_endpoints (hπ : Valid X π) (hP : P ⊆ π)
    (hH : H ⊆ marks X π) {p : A × A} (hp : p ∈ π) :
    ((false,p.1) ∈ seedSet P H ↔ p ∈ P) ∧
    ((true,p.2) ∈ seedSet P H ↔ p ∈ P) := by
  have hi (g : A × A → A) (hinj : Set.InjOn g {q : A × A | q ∈ π}) :
      g p ∈ P.image g ↔ p ∈ P := by
    constructor
    · intro hx
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hx
      have he' : q = p := hinj (hP hq) hp he
      exact he' ▸ hq
    · exact fun h => Finset.mem_image_of_mem g h
  have hn : p.1 ∉ H := fun h =>
    (Finset.mem_sdiff.mp (hH h)).2 (Finset.mem_image_of_mem Prod.fst hp)
  rw [seed_hole_mem,holes_seedSet,Finset.mem_union,hi Prod.fst hπ.2.2.2,
    seed_double_mem,doubles_seedSet,hi Prod.snd hπ.2.2.1]
  simp [hn]

lemma filter_seedSet_eq_sdiff (hπ : Valid X π) (hP : P ⊆ π)
    (hH : H ⊆ marks X π) :
    (π.filter fun p => (true,p.2) ∉ seedSet P H) = π \ P := by
  ext p
  rw [Finset.mem_filter]
  refine Iff.trans ?_ Finset.mem_sdiff.symm
  exact and_congr_right fun hp =>
    not_congr (seedSet_endpoints hπ hP hH hp).2

/-- Every unselected doublon retains its original partner. -/
lemma valid_seed_rest (hπ : Valid X π) (hP : P ⊆ π)
    (hH : H ⊆ marks X π) :
    Valid (X \ seedSet P H) (π \ P) := by
  have h (p : A × A) (hp : p ∈ π) :
      ((false,p.1) ∈ X \ seedSet P H ↔ p ∉ P) ∧
      ((true,p.2) ∈ X \ seedSet P H ↔ p ∉ P) := by
    obtain ⟨hx,hy⟩ := seed_pair_ends hπ hp
    obtain ⟨hx',hy'⟩ := seedSet_endpoints hπ hP hH hp
    simp [Finset.mem_sdiff,hx,hy,hx',hy']
  have he : (π.filter fun p => (false,p.1) ∈ X \ seedSet P H) = π \ P := by
    ext p
    rw [Finset.mem_filter]
    refine Iff.trans ?_ Finset.mem_sdiff.symm
    exact and_congr_right fun hp => (h p hp).1
  rw [← he]
  exact valid_restrict_holes hπ Finset.sdiff_subset
    (fun p hp => (h p hp).1.trans (h p hp).2.symm)

/-! ## Joining matchings on complementary configurations -/

private lemma seed_pair_separate (hP : Valid S P) (hR : Valid (X \ S) R)
    {p q : A × A} (hp : p ∈ P) (hq : q ∈ R) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  obtain ⟨hx,hy⟩ := seed_pair_ends hP hp
  obtain ⟨hu,hv⟩ := seed_pair_ends hR hq
  constructor
  · intro he
    rw [he] at hx
    exact (Finset.mem_sdiff.mp hu).2 hx
  · intro he
    rw [he] at hy
    exact (Finset.mem_sdiff.mp hv).2 hy

lemma seed_pairs_disjoint (hP : Valid S P) (hR : Valid (X \ S) R) :
    Disjoint P R := by
  exact Finset.disjoint_left.mpr fun _ hp hr =>
    (seed_pair_separate hP hR hp hr).1 rfl

omit [Fintype A] in
private lemma seed_inj_union {g : A × A → A}
    (hP : Set.InjOn g {p : A × A | p ∈ P})
    (hR : Set.InjOn g {p : A × A | p ∈ R})
    (hne : ∀ p ∈ P, ∀ q ∈ R, g p ≠ g q) :
    Set.InjOn g {p : A × A | p ∈ P ∪ R} := by
  intro p hp q hq he
  change p ∈ P ∪ R at hp
  change q ∈ P ∪ R at hq
  rcases Finset.mem_union.mp hp with hp|hp <;>
    rcases Finset.mem_union.mp hq with hq|hq
  · exact hP hp hq he
  · exact (hne p hp q hq he).elim
  · exact (hne q hq p hp he.symm).elim
  · exact hR hp hq he

/-- Joining any two matchings on the seed set and its complement
gives a matching on the original configuration. -/
lemma valid_seed_union (hS : S ⊆ X) (hP : Valid S P) (hR : Valid (X \ S) R) :
    Valid X (P ∪ R) := by
  have hd : doubles S ⊆ doubles X := by
    intro y hy
    exact seed_double_mem.mp (hS (seed_double_mem.mpr hy))
  have he : doubles (X \ S) = doubles X \ doubles S := by
    ext y
    simp [doubles]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Finset.image_union,hP.1,hR.1,he,Finset.union_sdiff_of_subset hd]
  · rw [Finset.image_union]
    apply Finset.union_subset
    · intro x hx
      exact seed_hole_mem.mp (hS (seed_hole_mem.mpr (hP.2.1 hx)))
    · intro x hx
      exact seed_hole_mem.mp
        (Finset.mem_sdiff.mp (seed_hole_mem.mpr (hR.2.1 hx))).1
  · exact seed_inj_union hP.2.2.1 hR.2.2.1
      (fun _ hp _ hq => (seed_pair_separate hP hR hp hq).2)
  · exact seed_inj_union hP.2.2.2 hR.2.2.2
      (fun _ hp _ hq => (seed_pair_separate hP hR hp hq).1)

/-- Joining leaves the two sets of marks unchanged. -/
lemma marks_seed_union (hS : S ⊆ X) (hP : Valid S P) (hR : Valid (X \ S) R) :
    marks X (P ∪ R) = marks S P ∪ marks (X \ S) R := by
  have he : holes (X \ S) = holes X \ holes S := by
    ext x
    simp [holes]
  ext x
  simp only [marks,Finset.image_union,he,Finset.mem_sdiff,Finset.mem_union]
  by_cases hx : x ∈ holes S
  · have hx' : x ∈ holes X := seed_hole_mem.mp (hS (seed_hole_mem.mpr hx))
    have hn : x ∉ R.image Prod.fst := by
      intro hr
      have ht := hR.2.1 hr
      rw [he] at ht
      exact (Finset.mem_sdiff.mp ht).2 hx
    simp [hx,hx',hn]
  · have hn : x ∉ P.image Prod.fst := fun hp => hx (hP.2.1 hp)
    simp [hx,hn]

lemma seed_marks_disjoint (X S : Config A) (P R : Pairs A) :
    Disjoint (marks S P) (marks (X \ S) R) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hh := (Finset.mem_sdiff.mp hx).1
  have ht := (Finset.mem_sdiff.mp hy).1
  exact (Finset.mem_sdiff.mp (seed_hole_mem.mpr ht)).2 (seed_hole_mem.mpr hh)

/-- The filter in `started` recovers the complementary matching. -/
lemma filter_seed_union (hP : Valid S P) (hR : Valid (X \ S) R) :
    ((P ∪ R).filter fun p => (true,p.2) ∉ S) = R := by
  ext p
  rw [Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨h,hn⟩
    exact h.resolve_left fun hp => hn (seed_pair_ends hP hp).2
  · intro hp
    exact ⟨Or.inr hp,(Finset.mem_sdiff.mp (seed_pair_ends hR hp).2).2⟩

end Restriction

/-! ## The finite change of variables -/

/-- Reindex the original matching and its two independent selections by
the seed configuration, its matching and the complementary matching.
The inverse joins the two matchings and selects all marks of the first. -/
theorem sum_seed_split (X : Config A)
    (F : Pairs A → Pairs A → Finset A → ℝ) :
    (∑ π ∈ matchings X, ∑ P ∈ π.powerset, ∑ H ∈ (marks X π).powerset,
      F π P H) =
    ∑ S ∈ X.powerset, ∑ P ∈ matchings S, ∑ R ∈ matchings (X \ S),
      F (P ∪ R) P (marks S P) := by
  let D : Finset (Σ _ : Pairs A, Pairs A × Finset A) :=
    (matchings X).sigma fun π => π.powerset ×ˢ (marks X π).powerset
  let E : Finset (Σ _ : Config A, Pairs A × Pairs A) :=
    X.powerset.sigma fun S => matchings S ×ˢ matchings (X \ S)
  let toParts : (Σ _ : Pairs A, Pairs A × Finset A) →
      (Σ _ : Config A, Pairs A × Pairs A) :=
    fun z => ⟨seedSet z.2.1 z.2.2,(z.2.1,z.1 \ z.2.1)⟩
  let fromParts : (Σ _ : Config A, Pairs A × Pairs A) →
      (Σ _ : Pairs A, Pairs A × Finset A) :=
    fun z => ⟨z.2.1 ∪ z.2.2,(z.2.1,marks z.1 z.2.1)⟩
  let G : (Σ _ : Pairs A, Pairs A × Finset A) → ℝ :=
    fun z => F z.1 z.2.1 z.2.2
  have memD (π P : Pairs A) (H : Finset A) :
      (⟨π,(P,H)⟩ : Σ _ : Pairs A, Pairs A × Finset A) ∈ D ↔
        Valid X π ∧ P ⊆ π ∧ H ⊆ marks X π := by
    simp only [D,Finset.mem_sigma,Finset.mem_product,Finset.mem_powerset,
      matchings,Finset.mem_filter,Finset.mem_univ,true_and]
  have memE (S : Config A) (P R : Pairs A) :
      (⟨S,(P,R)⟩ : Σ _ : Config A, Pairs A × Pairs A) ∈ E ↔
        S ⊆ X ∧ Valid S P ∧ Valid (X \ S) R := by
    simp only [E,Finset.mem_sigma,Finset.mem_product,Finset.mem_powerset,
      matchings,Finset.mem_filter,Finset.mem_univ,true_and]
  have hleft : ∀ z ∈ D, fromParts (toParts z) = z := by
    rintro ⟨π,⟨P,H⟩⟩ hz
    obtain ⟨_,hP,hH⟩ := (memD π P H).mp hz
    dsimp only [fromParts,toParts]
    rw [Finset.union_sdiff_of_subset hP,marks_seedSet hP hH]
  calc
    _ = ∑ z ∈ D, G z := by
      simp only [D,G,Finset.sum_sigma,Finset.sum_product]
    _ = ∑ z ∈ E, G (fromParts z) := by
      refine Finset.sum_nbij' toParts fromParts ?_ ?_ hleft ?_
        (fun z hz => congrArg G (hleft z hz).symm)
      · rintro ⟨π,⟨P,H⟩⟩ hz
        obtain ⟨hπ,hP,hH⟩ := (memD π P H).mp hz
        exact (memE (seedSet P H) P (π \ P)).mpr
          ⟨seedSet_subset hπ hP hH,valid_seedSet hπ hP H,
            valid_seed_rest hπ hP hH⟩
      · rintro ⟨S,⟨P,R⟩⟩ hz
        obtain ⟨hS,hP,hR⟩ := (memE S P R).mp hz
        refine (memD (P ∪ R) P (marks S P)).mpr
          ⟨valid_seed_union hS hP hR,Finset.subset_union_left,?_⟩
        rw [marks_seed_union hS hP hR]
        exact Finset.subset_union_left
      · rintro ⟨S,⟨P,R⟩⟩ hz
        obtain ⟨_,hP,hR⟩ := (memE S P R).mp hz
        dsimp only [toParts,fromParts]
        rw [seedSet_marks hP,
          Finset.union_sdiff_cancel_left (seed_pairs_disjoint hP hR)]
    _ = _ := by
      simp only [E,G,fromParts,Finset.sum_sigma,Finset.sum_product]

/-! ## Factorization of the seeded weight -/

private lemma seed_bernoulli_union {ι : Type} [DecidableEq ι]
    (f : ι → ℝ) {B D : Finset ι} (hd : Disjoint B D) :
    bernoulli f (B ∪ D) B =
      (∏ x ∈ B, f x) * ∏ x ∈ D, (1-f x) := by
  rw [bernoulli,Finset.prod_union hd]
  congr 1
  · exact Finset.prod_congr rfl fun x hx => ite_eq_left hx
  · refine Finset.prod_congr rfl fun x hx => ite_eq_right ?_
    intro h
    exact Finset.disjoint_left.mp hd h hx

variable (W : Weights A)

/-- The factor belonging to the selected pairs and selected single marks. -/
def seedWeight (S : Config A) (P : Pairs A) :=
  (∏ p ∈ P, W.w p.1 p.2 * W.seed.pair p.1 p.2) *
    ∏ x ∈ marks S P, W.seed.single x

/-- The unselected pairs and marks carry exactly the tilted weight.
The factorization holds even when some selection rates vanish. -/
theorem weight_seed_union {X S : Config A} {P R : Pairs A}
    (hS : S ⊆ X) (hP : Valid S P) (hR : Valid (X \ S) R) :
    weight W X false (P ∪ R) *
      (bernoulli (fun p => W.seed.pair p.1 p.2) (P ∪ R) P *
       bernoulli W.seed.single (marks X (P ∪ R)) (marks S P)) =
      seedWeight W S P * weight W (X \ S) true R := by
  have hd := seed_pairs_disjoint hP hR
  have hm := seed_marks_disjoint X S P R
  rw [marks_seed_union hS hP hR,seed_bernoulli_union _ hd,
    seed_bernoulli_union _ hm]
  simp [weight,seedWeight,Finset.prod_union hd,Finset.prod_mul_distrib]
  ring

/-- Expand the initial expectation as a sum over complementary matchings.
The only normalization here is the original partition function. -/
theorem startMean_mul_partition {X : Config A}
    (hz : 0 < partition W X false) (g : Pairs A → Config A → ℝ) :
    startMean W X g * partition W X false =
      ∑ S ∈ X.powerset, ∑ P ∈ matchings S, seedWeight W S P *
        ∑ R ∈ matchings (X \ S), weight W (X \ S) true R * g (P ∪ R) S := by
  let F (π P : Pairs A) (H : Finset A) :=
    weight W X false π *
      (bernoulli (fun p => W.seed.pair p.1 p.2) π P *
       bernoulli W.seed.single (marks X π) H * g π (seedSet P H))
  rw [startMean,mean,div_mul_cancel₀ _ hz.ne']
  calc
    _ = ∑ π ∈ matchings X, ∑ P ∈ π.powerset, ∑ H ∈ (marks X π).powerset,
        F π P H := by
      simp only [F,Finset.mul_sum]
    _ = _ := by
      rw [sum_seed_split X F]
      refine Finset.sum_congr rfl fun S hS =>
        Finset.sum_congr rfl fun P hp => ?_
      have hs : S ⊆ X := Finset.mem_powerset.mp hS
      have hP : Valid S P := (Finset.mem_filter.mp hp).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R hr => ?_
      have hR : Valid (X \ S) R := (Finset.mem_filter.mp hr).2
      dsimp only [F]
      rw [seedSet_marks hP,← mul_assoc,weight_seed_union W hs hP hR,mul_assoc]

/-! ## Conditional law of the remaining matching -/

/-- A tilted sum is unchanged by replacing its integrand by its mean.
When there is no matching, both sums are empty. -/
private lemma sum_tilted_mean (hw : ∀ x y, 0 < W.w x y)
    (hs : W.seed.bounded) (Y : Config A) (f : Pairs A → ℝ) :
    (∑ R ∈ matchings Y, weight W Y true R * f R) =
      ∑ R ∈ matchings Y, weight W Y true R * mean W Y true f := by
  by_cases he : (matchings Y).Nonempty
  · have hz : 0 < partition W Y true :=
      Finset.sum_pos (fun R _ => weight_pos W hw hs Y true R) he
    symm
    rw [← Finset.sum_mul]
    change partition W Y true * mean W Y true f = _
    rw [mul_comm,mean,div_mul_cancel₀ _ hz.ne']
  · simp only [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]

/-- Conditional law of the rest of a seeded matching in Corollary 4.2.
Given the seed configuration, the original matching restricted to the
remaining doublons has the tilted law on the complementary defects. -/
theorem startMean_rest (hw : ∀ x y, 0 < W.w x y) (hs : W.seed.bounded)
    {X : Config A} (ha : allowed X) (f : Config A → Pairs A → ℝ) :
    startMean W X (fun π S => f S (π.filter fun p => (true,p.2) ∉ S)) =
      startMean W X (fun _ S => mean W (X \ S) true (f S)) := by
  have hz := partition_pos W hw hs ha false
  apply mul_right_cancel₀ hz.ne'
  rw [startMean_mul_partition W hz,startMean_mul_partition W hz]
  refine Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun P hp => congrArg (seedWeight W S P * ·) ?_
  have hP : Valid S P := (Finset.mem_filter.mp hp).2
  calc
    _ = ∑ R ∈ matchings (X \ S), weight W (X \ S) true R * f S R := by
      refine Finset.sum_congr rfl fun R hr => ?_
      have hR : Valid (X \ S) R := (Finset.mem_filter.mp hr).2
      exact congrArg (fun Q => weight W (X \ S) true R * f S Q)
        (filter_seed_union hP hR)
    _ = _ := sum_tilted_mean W hw hs (X \ S) (f S)

end Match

end FromZero
