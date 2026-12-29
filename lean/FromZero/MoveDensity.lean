-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalMove
public import FromZero.Cleaning
public import FromZero.SeedGain
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

section DensityHelpers

variable {A : Type} [Fintype A] [DecidableEq A]

private def densityActive (u : Defect A) (π : Pairs A) : Pairs A :=
  π.filter fun p => u = (false, p.1) ∨ u = (true, p.2)

private lemma density_pair_mem {X : Config A} {π : Pairs A}
    (hπ : Valid X π) {p : A × A} (hp : p ∈ π) :
    (false, p.1) ∈ X ∧ (true, p.2) ∈ X := by
  constructor
  · have hh : p.1 ∈ holes X :=
      hπ.2.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    simpa [holes] using hh
  · have hd : p.2 ∈ doubles X := by
      rw [← hπ.1]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    simpa [doubles] using hd

omit [Fintype A] in
private lemma density_site_fixed {X : Config A} {u : Defect A} {z : A}
    {b : Bool} {x : A} (hz : (u.1, z) ∉ X)
    (hx : (b, x) ∈ X) (hne : u ≠ (b, x)) :
    moveSite u z b x = x := by
  rw [moveSite_eq]
  by_cases hb : b = u.1
  · rw [ite_eq_left hb]
    have hxu : x ≠ u.2 := by
      intro he
      apply hne
      exact Prod.ext hb.symm he.symm
    have hxz : x ≠ z := by
      intro he
      apply hz
      simpa only [hb, he] using hx
    simp [Equiv.swap_apply_def, hxu, hxz]
  · rw [ite_eq_right hb]

omit [Fintype A] in
private lemma density_active_eq {u : Defect A} {π τ : Pairs A}
    (h : ∀ v, incident π u v ↔ incident τ u v) :
    densityActive u π = densityActive u τ := by
  have hsub : ∀ (π τ : Pairs A),
      (∀ v, incident π u v → incident τ u v) →
      densityActive u π ⊆ densityActive u τ := by
    intro π τ hinc p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hu⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hu⟩
    rcases hu with he | he
    · have hi : incident π u (true, p.2) := by
        rw [he]
        simp [incident, hp]
      have hi' := hinc (true, p.2) hi
      rw [he] at hi'
      simpa [incident] using hi'
    · have hi : incident π u (false, p.1) := by
        rw [he]
        simp [incident, hp]
      have hi' := hinc (false, p.1) hi
      rw [he] at hi'
      simpa [incident] using hi'
  ext p
  exact ⟨fun hp => hsub π τ (fun v => (h v).mp) hp,
    fun hp => hsub τ π (fun v => (h v).mpr) hp⟩

private lemma density_active_empty {X : Config A} {π : Pairs A}
    {u : Defect A} (hu : u.1 = false) (hm : u.2 ∈ marks X π) :
    densityActive u π = ∅ := by
  ext p
  have hn : p ∉ densityActive u π := by
    intro hp
    rcases Finset.mem_filter.mp hp with ⟨hp, he | he⟩
    · exact (Finset.mem_sdiff.mp hm).2
        (Finset.mem_image.mpr ⟨p, hp, (congrArg Prod.snd he).symm⟩)
    · have hb : u.1 = true := congrArg Prod.fst he
      rw [hu] at hb
      cases hb
  simp [hn]

private lemma density_weight_false (W : Weights A) (X : Config A)
    (π : Pairs A) :
    weight W X false π = ∏ p ∈ π, W.w p.1 p.2 := by
  simp [weight]

private lemma density_weight_ratio (W : Weights A)
    (hw : ∀ x y, 0 < W.w x y)
    {X : Config A} {u : Defect A} {z : A}
    (hz : (u.1, z) ∉ X) {π : Pairs A} (hπ : Valid X π) :
    weight W (X.image (move u z)) false (movePairs u z π) /
        weight W X false π =
      ∏ p ∈ densityActive u π,
        W.w (moveSite u z false p.1) (moveSite u z true p.2) /
          W.w p.1 p.2 := by
  have hmove :
      weight W (X.image (move u z)) false (movePairs u z π) =
        ∏ p ∈ π, W.w (moveSite u z false p.1) (moveSite u z true p.2) := by
    simpa using weight_move_eq W X u z false π
  rw [hmove, density_weight_false W X π, ← Finset.prod_div_distrib]
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro p hp hn
  have hn' : ¬ (u = (false, p.1) ∨ u = (true, p.2)) := by
    intro h
    apply hn
    exact Finset.mem_filter.mpr ⟨hp, h⟩
  have hmem := density_pair_mem hπ hp
  rw [density_site_fixed hz hmem.1 (not_or.mp hn').1,
    density_site_fixed hz hmem.2 (not_or.mp hn').2]
  exact div_self (ne_of_gt (hw p.1 p.2))

private lemma density_marks_sum (X : Config A) (u : Defect A) (z : A)
    (hz : (u.1, z) ∉ X) (π : Pairs A) (g : A → ℝ) :
    (∑ x ∈ marks (X.image (move u z)) (movePairs u z π), g x) =
      (∑ x ∈ marks X π, g x) +
        (if u.1 then 0 else (g z - g u.2) * ind (u.2 ∈ marks X π)) := by
  rw [marks_move, Finset.sum_image]
  · cases hb : u.1 with
    | false =>
      have hzmark : z ∉ marks X π := by
        intro h
        have hx : (false, z) ∈ X := by
          simpa [holes] using (Finset.mem_sdiff.mp h).1
        exact hz (by simpa only [hb] using hx)
      calc
        (∑ x ∈ marks X π, g (moveSite u z false x)) =
            ∑ x ∈ marks X π,
              (g x + if x = u.2 then g z - g u.2 else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases hxu : x = u.2
          · subst x
            have hsite : moveSite u z false u.2 = z := by
              simp [moveSite_eq, hb]
            simp [hsite]
          · have hxz : x ≠ z := by
              intro he
              apply hzmark
              simpa only [he] using hx
            have hsite : moveSite u z false x = x := by
              rw [moveSite_eq]
              simp [hb, Equiv.swap_apply_def, hxu, hxz]
            simp [hsite, hxu]
        _ = _ := by
          rw [Finset.sum_add_distrib]
          by_cases hm : u.2 ∈ marks X π <;> simp [hm, ind]
    | true =>
      simp [moveSite_eq, hb]
  · intro x hx y hy hxy
    exact moveSite_injective u z false hxy

private lemma density_mean_congr (W : Weights A) (X : Config A) (b : Bool)
    {f g : Pairs A → ℝ}
    (h : ∀ π ∈ matchings X, f π = g π) :
    mean W X b f = mean W X b g := by
  unfold mean
  congr 1
  apply Finset.sum_congr rfl
  intro π hπ
  rw [h π hπ]

private lemma density_mean_add_mul (W : Weights A) (X : Config A) (b : Bool)
    (f h : Pairs A → ℝ) (c : ℝ) :
    mean W X b (fun π => f π + c * h π) =
      mean W X b f + c * mean W X b h := by
  unfold mean
  have hs :
      (∑ π ∈ matchings X, weight W X b π * (f π + c * h π)) =
        (∑ π ∈ matchings X, weight W X b π * f π) +
          c * ∑ π ∈ matchings X, weight W X b π * h π := by
    calc
      _ = ∑ π ∈ matchings X,
          (weight W X b π * f π + c * (weight W X b π * h π)) := by
        apply Finset.sum_congr rfl
        intro π hπ
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs]
  ring

private lemma density_mean_move (W : Weights A) (X : Config A)
    (u : Defect A) (z : A) (b : Bool) (f : Pairs A → ℝ) :
    mean W (X.image (move u z)) b f =
      (∑ π ∈ matchings X,
        weight W (X.image (move u z)) b (movePairs u z π) *
          f (movePairs u z π)) /
        partition W (X.image (move u z)) b := by
  unfold mean
  rw [← matchings_image_movePairs X u z, Finset.sum_image]
  intro π hπ τ hτ h
  exact movePairs_injective u z h

private lemma density_mean_ratio (W : Weights A) (X : Config A)
    (u : Defect A) (z : A) (t : Pairs A → ℝ)
    (ht : ∀ π ∈ matchings X,
      weight W X false π * t π =
        weight W (X.image (move u z)) false (movePairs u z π)) :
    mean W X false t =
      partition W (X.image (move u z)) false / partition W X false := by
  unfold mean
  congr 1
  rw [partition_move_eq W X u z false]
  exact Finset.sum_congr rfl ht

private lemma density_mean_reweight (W : Weights A) (X : Config A)
    (u : Defect A) (z : A) (t f : Pairs A → ℝ)
    (hX : partition W X false ≠ 0)
    (hY : partition W (X.image (move u z)) false ≠ 0)
    (ht : ∀ π ∈ matchings X,
      weight W X false π * t π =
        weight W (X.image (move u z)) false (movePairs u z π)) :
    mean W X false t * mean W (X.image (move u z)) false f =
      mean W X false (fun π => t π * f (movePairs u z π)) := by
  rw [density_mean_ratio W X u z t ht,
    density_mean_move W X u z false f]
  unfold mean
  have hs :
      (∑ π ∈ matchings X,
        weight W X false π * (t π * f (movePairs u z π))) =
      ∑ π ∈ matchings X,
        weight W (X.image (move u z)) false (movePairs u z π) *
          f (movePairs u z π) := by
    apply Finset.sum_congr rfl
    intro π hπ
    rw [← mul_assoc, ht π hπ]
  rw [hs]
  field_simp [hX, hY]

private lemma density_transport (W : Weights A) (X : Config A)
    (u : Defect A) (z : A) (g : A → ℝ) (t : Pairs A → ℝ)
    (hz : (u.1, z) ∉ X)
    (hX : partition W X false ≠ 0)
    (hY : partition W (X.image (move u z)) false ≠ 0)
    (ht : ∀ π ∈ matchings X,
      weight W X false π * t π =
        weight W (X.image (move u z)) false (movePairs u z π))
    (hmark : ∀ π ∈ matchings X, u.1 = false →
      u.2 ∈ marks X π → t π = 1) :
    mean W X false t * count W (X.image (move u z)) g =
      mean W X false (fun π => t π * ∑ x ∈ marks X π, g x) +
        (if u.1 then 0 else (g z - g u.2) * markProb W X u.2) := by
  calc
    _ = mean W X false (fun π =>
        t π * ∑ x ∈ marks (X.image (move u z)) (movePairs u z π), g x) := by
      rw [count_eq_mean W (X.image (move u z)) g]
      exact density_mean_reweight W X u z t
        (fun τ => ∑ x ∈ marks (X.image (move u z)) τ, g x) hX hY ht
    _ = mean W X false (fun π =>
        t π * (∑ x ∈ marks X π, g x) +
          (if u.1 then 0 else (g z - g u.2) * ind (u.2 ∈ marks X π))) := by
      apply density_mean_congr
      intro π hπ
      rw [density_marks_sum X u z hz π g]
      cases hb : u.1 with
      | false =>
        by_cases hm : u.2 ∈ marks X π
        · rw [hmark π hπ hb hm]
          simp
        · simp [ind, hm]
      | true =>
        simp
    _ = _ := by
      cases hb : u.1 with
      | false =>
        simpa [hb, markProb] using
          (density_mean_add_mul W X false
            (fun π => t π * (∑ x ∈ marks X π, g x))
            (fun π => ind (u.2 ∈ marks X π)) (g z - g u.2))
      | true =>
        simp

end DensityHelpers

variable {d : Dim} {r L : ℕ} [NeZero L] {X : Config (V d L)} {u : Defect (V d L)}
    {z : V d L}

/-- The weight ratio is determined by the partner of the moved object.
The change of position of a free mark contributes separately. -/
theorem move_density (ha : allowed X) (hm : nearMove (distance (d := d)) r X u z)
    (g : V d L → ℝ) :
    let W := bare (d := d) (L := L)
    ∃ t : Pairs (V d L) → ℝ,
      (∀ π, Valid X π → t π ∈ Set.Icc (0:ℝ) (moveConst d r)) ∧
      (∀ π τ, Valid X π → Valid X τ → (∀ v, incident π u v ↔ incident τ u v) →
        t π = t τ) ∧
      1 ≤ moveConst d r * mean W X false t ∧
      mean W X false t * count W (X.image (move u z)) g =
        mean W X false (fun π => t π * ∑ x ∈ marks X π, g x) +
        (if u.1 then 0 else (g z - g u.2) * markProb W X u.2) := by
  let W : Weights (V d L) := bare (d := d) (L := L)
  have hs : W.seed.bounded := by
    norm_num [W, bare, law, Seeds.bounded]
  have hw : ∀ x y, 0 < W.w x y := by
    intro x y
    change 0 < kernel d.toNat (distance (d := d)) x y
    exact kernel_pos (fun a b => distance_nonneg a b) x y
  have haY : allowed (X.image (move u z)) :=
    (allowed_image_move (X := X) u z).2 ha
  have hZX : 0 < partition W X false :=
    partition_pos W hw hs ha false
  have hZY : 0 < partition W (X.image (move u z)) false :=
    partition_pos W hw hs haY false
  let t : Pairs (V d L) → ℝ := fun π =>
    weight W (X.image (move u z)) false (movePairs u z π) /
      weight W X false π
  have ht : ∀ π ∈ matchings X,
      weight W X false π * t π =
        weight W (X.image (move u z)) false (movePairs u z π) := by
    intro π hπ
    dsimp [t]
    field_simp [ne_of_gt (weight_pos W hw hs X false π)]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro π hv
    have hπ : π ∈ matchings X :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hc : Comparable (moveConst d r)
        (weight W X false π)
        (weight W (X.image (move u z)) false (movePairs u z π)) :=
      weight_comparable_law (s := W.seed) hs hm false hπ
    dsimp [t]
    constructor
    · exact div_nonneg
        (le_of_lt (weight_pos W hw hs (X.image (move u z)) false
          (movePairs u z π)))
        (le_of_lt (weight_pos W hw hs X false π))
    · exact (div_le_iff₀ (weight_pos W hw hs X false π)).2 hc.2
  · intro π τ hπ hτ hi
    dsimp [t]
    rw [density_weight_ratio W hw hm.2.1 hπ,
      density_weight_ratio W hw hm.2.1 hτ,
      density_active_eq hi]
  · have hc : Comparable (moveConst d r)
        (partition W X false)
        (partition W (X.image (move u z)) false) :=
      partition_comparable_law (s := W.seed) hs hm false
    rw [density_mean_ratio W X u z t ht, ← mul_div_assoc]
    exact (le_div_iff₀ hZX).2 (by simpa only [one_mul] using hc.1)
  · refine density_transport W X u z g t hm.2.1
      (ne_of_gt hZX) (ne_of_gt hZY) ht ?_
    intro π hπ hb hmark
    have hv : Valid X π := (Finset.mem_filter.mp hπ).2
    dsimp [t]
    rw [density_weight_ratio W hw hm.2.1 hv,
      density_active_empty hb hmark]
    simp

end FromZero.Match
