-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiberSum
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

private abbrev spliceBlock (a b : A) : Config A :=
  {(false,a),(true,b)}

omit [Fintype A] in
private lemma splice_rest_config (X : Config A) (a b : A)
    (ha : (false,a) ∉ X) (hb : (true,b) ∉ X) :
    (X ∪ spliceBlock a b) \ spliceBlock a b = X := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hv, hvB⟩
    exact hv.resolve_right hvB
  · intro hv
    refine ⟨Or.inl hv, ?_⟩
    intro hvB
    rcases (by
      simpa only [spliceBlock, Finset.mem_insert, Finset.mem_singleton] using hvB :
        v = (false,a) ∨ v = (true,b)) with heq | heq
    · exact ha (heq ▸ hv)
    · exact hb (heq ▸ hv)

private lemma splice_singleton_valid (a b : A) :
    Valid (spliceBlock a b) ({(a,b)} : Pairs A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    simp [doubles, spliceBlock]
  · intro y hy
    have hy' : y = a := by simpa using hy
    subst y
    simp [holes, spliceBlock]
  · intro p hp q hq _
    exact (Finset.mem_singleton.mp hp).trans
      (Finset.mem_singleton.mp hq).symm
  · intro p hp q hq _
    exact (Finset.mem_singleton.mp hp).trans
      (Finset.mem_singleton.mp hq).symm

omit [Fintype A] in
private lemma splice_move_config {Y : Config A} {a x : A}
    (ha : (false,a) ∈ Y) (hx : (false,x) ∈ Y) :
    Y.image (move (false,a) x) = Y := by
  ext v
  rw [mem_image_move]
  rcases v with ⟨t,y⟩
  cases t with
  | false =>
      by_cases hya : y = a
      · subst y
        simp [move, ha, hx]
      · by_cases hyx : y = x
        · subst y
          simp [move, ha, hx]
        · simp [move, Equiv.swap_apply_def, hya, hyx]
  | true =>
      simp [move]

private lemma splice_partner_exists {Y : Config A} {τ : Pairs A} {b : A}
    (hv : Valid Y τ) (hb : (true,b) ∈ Y) :
    ∃ x : A, (x,b) ∈ τ := by
  have hb' : b ∈ τ.image Prod.snd := by
    rw [hv.1]
    simpa only [doubles, Finset.mem_filter, Finset.mem_univ, true_and] using hb
  rcases Finset.mem_image.mp hb' with ⟨⟨x,y⟩, hp, h⟩
  change y = b at h
  subst y
  exact ⟨x,hp⟩

private def splicePartner (a b : A) (τ : Pairs A) : A :=
  if h : ∃ x : A, (x,b) ∈ τ then Classical.choose h else a

private lemma splicePartner_mem (a b : A) {τ : Pairs A}
    (h : ∃ x : A, (x,b) ∈ τ) :
    (splicePartner a b τ,b) ∈ τ := by
  simp only [splicePartner, dite_eq_left h]
  exact Classical.choose_spec h

private lemma splice_at (X : Config A) (a b x : A)
    (ha : (false,a) ∉ X) (hb : (true,b) ∉ X)
    {τ : Pairs A} (hv : Valid (X ∪ spliceBlock a b) τ)
    (hxb : (x,b) ∈ τ) :
    let π : Pairs A := movePairs (false,a) x τ \ {(a,b)}
    Valid X π ∧
      (∀ p ∈ τ, (false,p.1) ∉ spliceBlock a b →
        (true,p.2) ∉ spliceBlock a b → p ∈ π) ∧
      x ∈ insert a (holes X) ∧
      τ = movePairs (false,a) x (insert (a,b) π) := by
  dsimp only
  let σ : Pairs A := movePairs (false,a) x τ
  have hxholes : x ∈ holes (X ∪ spliceBlock a b) :=
    hv.2.1 (Finset.mem_image.mpr ⟨(x,b), hxb, rfl⟩)
  have hxY : (false,x) ∈ X ∪ spliceBlock a b := by
    simpa only [holes, Finset.mem_filter, Finset.mem_univ, true_and] using hxholes
  have hx : x ∈ insert a (holes X) := by
    rcases Finset.mem_union.mp hxY with hxX | hxB
    · apply Finset.mem_insert_of_mem
      simpa only [holes, Finset.mem_filter, Finset.mem_univ, true_and] using hxX
    · have hxa : x = a := by
        simpa [spliceBlock] using hxB
      simp [hxa]
  have haY : (false,a) ∈ X ∪ spliceBlock a b := by
    simp [spliceBlock]
  have hY := splice_move_config haY hxY
  have hvσ : Valid (X ∪ spliceBlock a b) σ := by
    have h := valid_move_of_valid (false,a) x hv
    rw [hY] at h
    exact h
  have hq : (a,b) ∈ σ := by
    change (a,b) ∈ movePairs (false,a) x τ
    rw [movePairs_eq_image]
    apply Finset.mem_image.mpr
    refine ⟨(x,b), hxb, ?_⟩
    simp [movePair, moveSite_eq]
  have hs : seedSet ({(a,b)} : Pairs A) (∅ : Finset A) =
      spliceBlock a b := by
    simp [seedSet, spliceBlock]
  have hvrest : Valid X (σ \ {(a,b)}) := by
    have hr := valid_seed_rest hvσ
      (Finset.singleton_subset_iff.mpr hq)
      (Finset.empty_subset (marks (X ∪ spliceBlock a b) σ))
    rw [hs, splice_rest_config X a b ha hb] at hr
    exact hr
  refine ⟨hvrest, ?_, hx, ?_⟩
  · intro p hp hpH hpD
    have hpa : p.1 ≠ a := by
      intro h
      apply hpH
      simp [spliceBlock, h]
    have hpx : p.1 ≠ x := by
      intro h
      have heq : p = (x,b) := hv.2.2.2 hp hxb h
      apply hpD
      simp [spliceBlock, heq]
    change p ∈ σ \ {(a,b)}
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · change p ∈ movePairs (false,a) x τ
      rw [movePairs_eq_image]
      refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
      apply Prod.ext
      · simp [movePair, moveSite_eq, Equiv.swap_apply_def, hpa, hpx]
      · simp [movePair, moveSite_eq]
    · simp only [Finset.mem_singleton]
      intro heq
      exact hpa (congrArg Prod.fst heq)
  · have hins : insert (a,b) (σ \ {(a,b)}) = σ := by
      ext p
      by_cases hp : p = (a,b)
      · subst p
        simp [hq]
      · simp [hp]
    change τ = movePairs (false,a) x (insert (a,b) (σ \ {(a,b)}))
    rw [hins]
    exact (movePairs_involutive (false,a) x τ).symm

theorem splice_map (X : Config A) (a b : A)
    (ha : (false,a) ∉ X) (hb : (true,b) ∉ X) :
    let B : Config A := {(false,a),(true,b)}
    ∃ F : Pairs A → Pairs A, (matchings (X ∪ B)).image F = matchings X ∧
      (∀ τ ∈ matchings (X ∪ B), ∀ p ∈ τ, (false,p.1) ∉ B → (true,p.2) ∉ B → p ∈ F τ) ∧
      ∀ τ ∈ matchings (X ∪ B), ∃ x ∈ insert a (holes X),
         τ = movePairs (false,a) x (insert (a,b) (F τ)) := by
  dsimp only
  let F : Pairs A → Pairs A := fun τ =>
    movePairs (false,a) (splicePartner a b τ) τ \ {(a,b)}
  have hspec (τ : Pairs A) (hτ : τ ∈ matchings (X ∪ spliceBlock a b)) :
      Valid X (F τ) ∧
        (∀ p ∈ τ, (false,p.1) ∉ spliceBlock a b →
          (true,p.2) ∉ spliceBlock a b → p ∈ F τ) ∧
        ∃ x ∈ insert a (holes X),
          τ = movePairs (false,a) x (insert (a,b) (F τ)) := by
    have hv : Valid (X ∪ spliceBlock a b) τ :=
      (Finset.mem_filter.mp hτ).2
    have hbY : (true,b) ∈ X ∪ spliceBlock a b := by
      simp [spliceBlock]
    have hx : (splicePartner a b τ,b) ∈ τ :=
      splicePartner_mem a b (splice_partner_exists hv hbY)
    rcases splice_at X a b (splicePartner a b τ) ha hb hv hx with
      ⟨hvalid, hkeep, hmem, hrec⟩
    exact ⟨hvalid, hkeep, splicePartner a b τ, hmem, hrec⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · ext π
    constructor
    · intro hπ
      rcases Finset.mem_image.mp hπ with ⟨τ, hτ, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hspec τ hτ).1⟩
    · intro hπ
      have hvπ : Valid X π := (Finset.mem_filter.mp hπ).2
      let τ : Pairs A := insert (a,b) π
      have hB : spliceBlock a b ⊆ X ∪ spliceBlock a b := by
        intro u hu
        exact Finset.mem_union.mpr (Or.inr hu)
      have hπrest : Valid ((X ∪ spliceBlock a b) \ spliceBlock a b) π := by
        rw [splice_rest_config X a b ha hb]
        exact hvπ
      have hvτ : Valid (X ∪ spliceBlock a b) τ := by
        dsimp only [τ]
        simpa only [Finset.singleton_union] using
          (valid_seed_union hB (splice_singleton_valid a b) hπrest)
      have hτ : τ ∈ matchings (X ∪ spliceBlock a b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvτ⟩
      have hqτ : (a,b) ∈ τ := by
        simp [τ]
      have hpartner : (splicePartner a b τ,b) ∈ τ :=
        splicePartner_mem a b ⟨a,hqτ⟩
      have heq : (splicePartner a b τ,b) = (a,b) :=
        hvτ.2.2.1 hpartner hqτ rfl
      have hxa : splicePartner a b τ = a :=
        congrArg Prod.fst heq
      have hmove : movePairs (false,a) a τ = τ := by
        rw [movePairs_eq_image]
        have hm : movePair (false,a) a = id := by
          funext p
          apply Prod.ext
          · by_cases hpa : p.1 = a <;>
              simp [movePair, moveSite_eq, hpa]
          · simp [movePair, moveSite_eq]
        rw [hm]
        simp
      have hqπ : (a,b) ∉ π := by
        intro hq
        have ha' : a ∈ holes X :=
          hvπ.2.1 (Finset.mem_image.mpr ⟨(a,b), hq, rfl⟩)
        apply ha
        simpa only [holes, Finset.mem_filter, Finset.mem_univ, true_and] using ha'
      have hFτ : F τ = π := by
        change movePairs (false,a) (splicePartner a b τ) τ \ {(a,b)} = π
        rw [hxa, hmove]
        ext p
        simp only [τ, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hp, hpq⟩
          exact hp.resolve_left hpq
        · intro hp
          refine ⟨Or.inr hp, ?_⟩
          intro heq
          exact hqπ (heq ▸ hp)
      exact Finset.mem_image.mpr ⟨τ, hτ, hFτ⟩
  · intro τ hτ
    exact (hspec τ hτ).2.1
  · intro τ hτ
    exact (hspec τ hτ).2.2

end FromZero.Match
