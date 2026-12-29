-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SeedPaths
public import FromZero.Changes
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
def touchProb (W : Weights A) (Y B : Config A) (π : Pairs A) :=
    ∑ P ∈ π.powerset, ∑ H ∈ (marks Y π).powerset,
       bernoulli (fun p => W.seed.pair p.1 p.2) π P *
       bernoulli W.seed.single (marks Y π) H * ind (¬Disjoint (seedSet P H) B)

/-! ## Individual defect marginals -/

private def seedDefectProb (W : Weights A) (Y : Config A)
    (π : Pairs A) (u : Defect A) :=
  ∑ P ∈ π.powerset, ∑ H ∈ (marks Y π).powerset,
    bernoulli (fun p => W.seed.pair p.1 p.2) π P *
    bernoulli W.seed.single (marks Y π) H * ind (u ∈ seedSet P H)

private lemma start_hole_mem {X : Config A} {x : A} :
    (false,x) ∈ X ↔ x ∈ holes X := by
  simp [holes]

private lemma start_double_mem {X : Config A} {x : A} :
    (true,x) ∈ X ↔ x ∈ doubles X := by
  simp [doubles]

/-- Either endpoint of a matching pair belongs to the seed set
exactly when that pair is selected. A matched hole cannot be a mark. -/
private lemma start_pair_mem_iff {Y : Config A} {π P : Pairs A}
    {H : Finset A} (hv : Valid Y π) (hP : P ⊆ π)
    (hH : H ⊆ marks Y π) {p : A × A} (hp : p ∈ π)
    {u : Defect A} (hu : u = (false,p.1) ∨ u = (true,p.2)) :
    u ∈ seedSet P H ↔ p ∈ P := by
  have hi (g : A × A → A) (hinj : Set.InjOn g {q : A × A | q ∈ π}) :
      g p ∈ P.image g ↔ p ∈ P := by
    constructor
    · intro hx
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hx
      have he' : q = p := hinj (hP hq) hp he
      exact he' ▸ hq
    · exact fun h => Finset.mem_image_of_mem g h
  rcases hu with rfl|rfl
  · have hn : p.1 ∉ H := fun h =>
      (Finset.mem_sdiff.mp (hH h)).2 (Finset.mem_image_of_mem Prod.fst hp)
    rw [start_hole_mem,holes_seedSet,Finset.mem_union,hi Prod.fst hv.2.2.2]
    simp only [hn,false_or]
  · rw [start_double_mem,doubles_seedSet,hi Prod.snd hv.2.2.1]

/-- The marginal of either endpoint equals the pair seed rate.
The independent sum over the single marks has mass one. -/
private lemma seedDefectProb_pair (W : Weights A)
    {Y : Config A} {π : Pairs A} (hv : Valid Y π)
    {p : A × A} (hp : p ∈ π) {u : Defect A}
    (hu : u = (false,p.1) ∨ u = (true,p.2)) :
    seedDefectProb W Y π u = W.seed.pair p.1 p.2 := by
  let f : A × A → ℝ := fun q => W.seed.pair q.1 q.2
  unfold seedDefectProb
  refine Eq.trans ?_ (bernoulli_marginal f hp)
  refine Finset.sum_congr rfl fun P hP => ?_
  calc
    _ = ∑ H ∈ (marks Y π).powerset,
        bernoulli f π P * bernoulli W.seed.single (marks Y π) H *
          ind (p ∈ P) := by
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [start_pair_mem_iff hv (Finset.mem_powerset.mp hP)
        (Finset.mem_powerset.mp hH) hp hu]
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum,bernoulli_sum,mul_one]
      by_cases h : p ∈ P <;> simp [ind,h]

/-- A marked hole can only be selected by its single seed.
The independent sum over the selected pairs has mass one. -/
private lemma seedDefectProb_mark (W : Weights A)
    {Y : Config A} {π : Pairs A} {x : A} (hx : x ∈ marks Y π) :
    seedDefectProb W Y π (false,x) = W.seed.single x := by
  unfold seedDefectProb
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (bernoulli_marginal W.seed.single hx)
  refine Finset.sum_congr rfl fun H _ => ?_
  calc
    _ = ∑ P ∈ π.powerset,
        bernoulli (fun p => W.seed.pair p.1 p.2) π P *
          bernoulli W.seed.single (marks Y π) H * ind (x ∈ H) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have hsub : P.image Prod.fst ⊆ π.image Prod.fst :=
        Finset.image_subset_image (Finset.mem_powerset.mp hP)
      have hn : x ∉ P.image Prod.fst := fun h =>
        (Finset.mem_sdiff.mp hx).2 (hsub h)
      rw [start_hole_mem,holes_seedSet,Finset.mem_union]
      simp only [hn,or_false]
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,bernoulli_sum,one_mul]
      by_cases h : x ∈ H <;> simp [ind,h]

/-- Every possible seed set is contained in the original configuration,
so a defect outside it has zero marginal. -/
private lemma seedDefectProb_outside (W : Weights A)
    {Y : Config A} {π : Pairs A} (hv : Valid Y π)
    {u : Defect A} (hu : u ∉ Y) :
    seedDefectProb W Y π u = 0 := by
  unfold seedDefectProb
  refine Finset.sum_eq_zero fun P hP => Finset.sum_eq_zero fun H hH => ?_
  have hp := Finset.mem_powerset.mp hP
  have hm := Finset.mem_powerset.mp hH
  have hsub : seedSet P H ⊆ Y := by
    rintro ⟨b,x⟩ hx
    cases b
    · rw [start_hole_mem,holes_seedSet,Finset.mem_union] at hx
      rw [start_hole_mem]
      rcases hx with hx|hx
      · exact (Finset.mem_sdiff.mp (hm hx)).1
      · obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
        exact hv.2.1 (Finset.mem_image_of_mem Prod.fst (hp hp'))
    · rw [start_double_mem,doubles_seedSet] at hx
      rw [start_double_mem,← hv.1]
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem Prod.snd (hp hp')
  have hn : u ∉ seedSet P H := fun h => hu (hsub h)
  simp [ind,hn]

/-! ## Union bound for the initial seeds -/

private lemma start_touch_ind_le {ι : Type} (S B : Finset ι) :
    ind (¬Disjoint S B) ≤ ∑ u ∈ B, ind (u ∈ S) := by
  have hn (u : ι) (_ : u ∈ B) : 0 ≤ ind (u ∈ S) := by
    unfold ind
    split <;> simp
  by_cases hd : Disjoint S B
  · simpa [ind,hd] using Finset.sum_nonneg hn
  obtain ⟨u,hs,hb⟩ := Finset.not_disjoint_iff.mp hd
  refine le_trans ?_ (Finset.single_le_sum hn hb)
  simp [ind,hd,hs]

/-- Average the deterministic union bound over both independent
seed choices and collect the contribution of each defect. -/
private lemma touchProb_le_sum_seedDefectProb
    {W : Weights A} (hs : W.seed.bounded)
    (Y B : Config A) (π : Pairs A) :
    touchProb W Y B π ≤ ∑ u ∈ B, seedDefectProb W Y π u := by
  calc
    _ ≤ ∑ P ∈ π.powerset, ∑ H ∈ (marks Y π).powerset,
        bernoulli (fun p => W.seed.pair p.1 p.2) π P *
          bernoulli W.seed.single (marks Y π) H *
            ∑ u ∈ B, ind (u ∈ seedSet P H) := by
      unfold touchProb
      refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun H _ => ?_
      refine mul_le_mul_of_nonneg_left (start_touch_ind_le (seedSet P H) B)
        (mul_nonneg ?_ ?_)
      · apply bernoulli_nonneg
        intro p
        exact hs.2 p.1 p.2
      · exact bernoulli_nonneg hs.1 _ _
    _ = _ := by
      unfold seedDefectProb
      simp_rw [Finset.mul_sum (s := B)]
      simp_rw [Finset.sum_comm (s := (marks Y π).powerset) (t := B)]
      rw [Finset.sum_comm (s := π.powerset) (t := B)]

theorem touchProb_le {W : Weights A} (hs : W.seed.bounded)
    {Y B : Config A} {π : Pairs A} (hv : Valid Y π)
    {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ p ∈ π, (false,p.1) ∈ B ∨ (true,p.2) ∈ B → W.seed.pair p.1 p.2 ≤ C)
    (hm : ∀ x ∈ marks Y π, (false,x) ∈ B → W.seed.single x ≤ C) :
    touchProb W Y B π ≤ B.card * C := by
  have hsingle (u : Defect A) (hu : u ∈ B) :
      seedDefectProb W Y π u ≤ C := by
    by_cases hy : u ∈ Y
    · rcases u with ⟨b,x⟩
      cases b
      · rw [start_hole_mem] at hy
        by_cases hx : x ∈ π.image Prod.fst
        · obtain ⟨p,hpπ,rfl⟩ := Finset.mem_image.mp hx
          rw [seedDefectProb_pair W hv hpπ
            (u := (false,p.1)) (Or.inl rfl)]
          exact hp p hpπ (Or.inl hu)
        · have hx' : x ∈ marks Y π := Finset.mem_sdiff.mpr ⟨hy,hx⟩
          rw [seedDefectProb_mark W hx']
          exact hm x hx' hu
      · rw [start_double_mem,← hv.1] at hy
        obtain ⟨p,hpπ,rfl⟩ := Finset.mem_image.mp hy
        rw [seedDefectProb_pair W hv hpπ
          (u := (true,p.2)) (Or.inr rfl)]
        exact hp p hpπ (Or.inr hu)
    · rw [seedDefectProb_outside W hv hy]
      exact hc
  calc
    touchProb W Y B π ≤ ∑ u ∈ B, seedDefectProb W Y π u :=
      touchProb_le_sum_seedDefectProb hs Y B π
    _ ≤ ∑ _u ∈ B, C := Finset.sum_le_sum hsingle
    _ = B.card * C := by rw [Finset.sum_const,nsmul_eq_mul]

end FromZero.Match
