-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LocalEntries
public import FromZero.SupportNear
public import FromZero.RealHoles
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Match
variable {A : Type} [Fintype A] [DecidableEq A]

/-- A sequence of local moves avoiding both endpoints of every
defect reserved for the final addition. -/
inductive Route (Q : Finset A) (B : Config A) (dist : A → A → ℝ) (r : ℕ) :
    Config A → Config A → ℕ → Prop where
  | refl (X) : Route Q B dist r X X 0
  | step {X Y : Config A} {j : ℕ} (u : Defect A) (z : A)
      (hu : u.2 ∈ Q) (hz : z ∈ Q) (hm : nearMove dist r X u z)
      (hs : u ∉ B) (ht : (u.1,z) ∉ B)
      (hr : Route Q B dist r (X.image (move u z)) Y j) : Route Q B dist r X Y (j+1)

/-- Each species has constant cardinality along a route. -/
lemma Route.counts {Q : Finset A} {B D F : Config A}
    {dist : A → A → ℝ} {r j : ℕ} (hr : Route Q B dist r D F j) :
    (holes F).card = (holes D).card ∧
    (doubles F).card = (doubles D).card := by
  induction hr with
  | refl => exact ⟨rfl,rfl⟩
  | step _ _ _ _ _ _ _ _ ih =>
    simpa only [holes_card_move,doubles_card_move] using ih

/-- If the endpoint is contained in the desired configuration, the
remaining deficits account for the entire increase of each species. -/
lemma Route.remainder_counts {Q : Finset A} {B D E F : Config A}
    {dist : A → A → ℝ} {r j k : ℕ} (hr : Route Q B dist r D F j)
    (hf : F ⊆ E)
    (hh : (holes D).card + k = (holes E).card)
    (hd : (doubles D).card + k = (doubles E).card) :
    (holes (E \ F)).card = k ∧ (doubles (E \ F)).card = k := by
  have hs : holes F ⊆ holes E := by
    intro x hx
    simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact hf hx
  have ht : doubles F ⊆ doubles E := by
    intro x hx
    simp only [doubles,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact hf hx
  have he : holes (E \ F) = holes E \ holes F := by
    ext x
    simp [holes]
  have he' : doubles (E \ F) = doubles E \ doubles F := by
    ext x
    simp [doubles]
  obtain ⟨h₁,h₂⟩ := hr.counts
  have h₃ := Finset.card_sdiff_add_card_eq_card hs
  have h₄ := Finset.card_sdiff_add_card_eq_card ht
  rw [he,he']
  constructor <;> omega

omit [Fintype A] in
private lemma route_move_fixed {u v : Defect A} {z : A}
    (hs : v ≠ u) (ht : v ≠ (u.1,z)) : move u z v = v := by
  refine Prod.ext rfl ?_
  change (if v.1 = u.1 then Equiv.swap u.2 z v.2 else v.2) = v.2
  by_cases hb : v.1 = u.1
  · rw [ite_eq_left hb]
    have h₁ : v.2 ≠ u.2 := fun he => hs (Prod.ext hb he)
    have h₂ : v.2 ≠ z := fun he => ht (Prod.ext hb he)
    exact Equiv.swap_apply_of_ne_of_ne h₁ h₂
  · rw [ite_eq_right hb]

/-- An excess defect has a deficit of the same species whenever
neither species decreases in cardinality. -/
private lemma route_target {D E : Config A} {u : Defect A}
    (hh : (holes D).card ≤ (holes E).card)
    (hd : (doubles D).card ≤ (doubles E).card)
    (hu : u ∈ D \ E) :
    ∃ z, (u.1,z) ∈ E \ D := by
  let S (C : Config A) (b : Bool) : Finset A :=
    Finset.univ.filter fun x => (b,x) ∈ C
  have hle (b : Bool) : (S D b).card ≤ (S E b).card := by
    cases b
    · exact hh
    · exact hd
  have hn : ¬ S E u.1 ⊆ S D u.1 := by
    intro hs
    have he := Finset.eq_of_subset_of_card_le hs (hle u.1)
    have hx : u.2 ∈ S E u.1 := by
      rw [he]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hu).1⟩
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mp hx).2
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hn
  simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hz hz'
  exact ⟨z,Finset.mem_sdiff.mpr ⟨hz,hz'⟩⟩

/-- Move each excess defect directly to a deficit of its species.
The route has exactly one step per element of `D \ E`. Its reserved
set consists of the deficits still unfilled at the endpoint. -/
theorem route_to_subset {Q : Finset A} {dist : A → A → ℝ} {r : ℕ}
    {D E : Config A}
    (hnear : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ r)
    (hout : ∀ v : Defect A, v.2 ∉ Q → (v ∈ D ↔ v ∈ E))
    (hh : (holes D).card ≤ (holes E).card)
    (hd : (doubles D).card ≤ (doubles E).card) :
    ∃ F, F ⊆ E ∧ Disjoint D (E \ F) ∧
      Route Q (E \ F) dist r D F (D \ E).card := by
  generalize hn : (D \ E).card = n
  induction n generalizing D with
  | zero =>
    have hf : D ⊆ E :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)
    exact ⟨D,hf,Finset.sdiff_disjoint.symm,Route.refl D⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := Finset.card_pos.mp
      (show 0 < (D \ E).card by omega)
    obtain ⟨z,hz⟩ := route_target hh hd hu
    obtain ⟨huD,huE⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hzE,hzD⟩ := Finset.mem_sdiff.mp hz
    have huQ : u.2 ∈ Q := by
      by_contra hq
      exact huE ((hout u hq).mp huD)
    have hzQ : z ∈ Q := by
      by_contra hq
      exact hzD ((hout (u.1,z) hq).mpr hzE)
    let T := D.image (move u z)
    have hmem (v : Defect A) (hv : v ≠ u) (hv' : v ≠ (u.1,z)) :
        v ∈ T ↔ v ∈ D := by
      unfold T
      rw [mem_image_move,route_move_fixed hv hv']
    have hout' : ∀ v : Defect A, v.2 ∉ Q → (v ∈ T ↔ v ∈ E) := by
      intro v hv
      refine (hmem v ?_ ?_).trans (hout v hv)
      · rintro rfl
        exact hv huQ
      · rintro rfl
        exact hv hzQ
    have hdiff : T \ E = (D \ E).erase u := by
      ext v
      simp only [Finset.mem_sdiff,Finset.mem_erase]
      by_cases hv : v = u
      · subst v
        have hnu : u ∉ T := not_mem_image_move_self hzD
        simp [hnu]
      by_cases hv' : v = (u.1,z)
      · subst v
        simp [hzE]
      rw [hmem v hv hv']
      exact ⟨fun h => ⟨hv,h⟩,fun h => h.2⟩
    have hn' : (T \ E).card = n := by
      rw [hdiff]
      have hc := Finset.card_erase_add_one hu
      omega
    have hh' : (holes T).card ≤ (holes E).card :=
      (holes_card_move D u z).le.trans hh
    have hd' : (doubles T).card ≤ (doubles E).card :=
      (doubles_card_move D u z).le.trans hd
    obtain ⟨F,hFE,hTB,hr⟩ := ih (D := T) hout' hh' hd' hn'
    have hs : u ∉ E \ F := fun hv => huE (Finset.mem_sdiff.mp hv).1
    have ht : (u.1,z) ∉ E \ F := by
      have hzt : (u.1,z) ∈ T := by
        unfold T
        rw [mem_image_move,move_target]
        exact huD
      exact Finset.disjoint_left.mp hTB hzt
    have hDB : Disjoint D (E \ F) := by
      refine Finset.disjoint_left.mpr ?_
      intro v hv hb
      have hvu : v ≠ u := fun he => hs (he ▸ hb)
      have hvz : v ≠ (u.1,z) := fun he => ht (he ▸ hb)
      exact Finset.disjoint_left.mp hTB ((hmem v hvu hvz).mpr hv) hb
    exact ⟨F,hFE,hDB,Route.step u z huQ hzQ
      ⟨huD,hzD,hnear _ huQ _ hzQ⟩ hs ht hr⟩

/-- Equality of the local missing charge fixes the number of electrons
inside the support. Exterior agreement then fixes the total number. -/
private lemma route_electron_card {d : Dim} {L : ℕ} [NeZero L]
    {Q : SetOfSites d L} {X Y : Occupation d L}
    (h : FromZero.Clean.adjacentOn (d := d) Q X Y) :
    X.card = Y.card := by
  have hin : (X.filter fun p => p.1 ∈ Q).card =
      (Y.filter fun p => p.1 ∈ Q).card := by
    have hc := h.2
    unfold missing at hc
    apply Nat.cast_injective (R := ℝ)
    linarith only [hc]
  have hout : X.filter (fun p => p.1 ∉ Q) =
      Y.filter (fun p => p.1 ∉ Q) := by
    ext ⟨x,σ⟩
    by_cases hx : x ∈ Q
    · simp [hx]
    · simp [hx,h.1 x hx σ]
  have hx := Finset.card_filter_add_card_filter_not
    (s := X) (fun p => p.1 ∈ Q)
  have hy := Finset.card_filter_add_card_filter_not
    (s := Y) (fun p => p.1 ∈ Q)
  rw [hin,hout] at hx
  exact hx.symm.trans hy

/-- The increase in the local doublon count is the common increase
in the two global defect counts. -/
private lemma route_growth {d : Dim} {L : ℕ} [NeZero L]
    {Q : SetOfSites d L} {X Y : Occupation d L}
    (h : FromZero.Clean.adjacentOn (d := d) Q X Y)
    (hd : ((doublons (d := d) X) ∩ Q).card ≤
      ((doublons (d := d) Y) ∩ Q).card) :
    let k := ((doublons (d := d) Y) ∩ Q).card -
      ((doublons (d := d) X) ∩ Q).card
    (holes (defects (d := d) X)).card + k =
      (holes (defects (d := d) Y)).card ∧
    (doubles (defects (d := d) X)).card + k =
      (doubles (defects (d := d) Y)).card := by
  intro k
  have hcard := route_electron_card (d := d) h
  have hx := charge_count (d := d) X
  have hy := charge_count (d := d) Y
  have hout : doublons (d := d) X \ Q = doublons (d := d) Y \ Q := by
    ext x
    by_cases hq : x ∈ Q
    · simp [hq]
    · simp [FixedU.doublons,hq,h.1 x hq 0,h.1 x hq 1]
  have h₁ := Finset.card_sdiff_add_card_inter (doublons (d := d) X) Q
  have h₂ := Finset.card_sdiff_add_card_inter (doublons (d := d) Y) Q
  rw [hout] at h₁
  unfold k
  simp only [extract_doubles] at hx hy ⊢
  constructor <;> omega

/-- Physical change decomposition for Proposition 4.1. All moves lie
inside the perturbation support and avoid the final balanced addition.
Local doublon conservation makes that addition empty. -/
theorem route_exists {d : Dim} {L r : ℕ} [NeZero L] {Q : SetOfSites d L}
    (hs : Perturbation.Supported (d := d) r Q) {X Y : Occupation d L}
    (h : FromZero.Clean.adjacentOn (d := d) Q X Y)
    (hd : ((doublons (d := d) X) ∩ Q).card ≤ ((doublons (d := d) Y) ∩ Q).card) :
    let D := defects (d := d) X
    let E := defects (d := d) Y
    ∃ F B j, j ≤ 2*r ∧ Route Q B (distance (d := d)) r D F j ∧
      E = F ∪ B ∧ (∀ u ∈ B, u.2 ∈ Q) ∧ Disjoint F B ∧ Disjoint D B ∧
      (B = ∅ ∨ addition (distance (d := d)) r D B) ∧
      (((doublons (d := d) X) ∩ Q).card = ((doublons (d := d) Y) ∩ Q).card → B = ∅) := by
  intro D E
  let k := ((doublons (d := d) Y) ∩ Q).card -
    ((doublons (d := d) X) ∩ Q).card
  have hg : (holes D).card + k = (holes E).card ∧
      (doubles D).card + k = (doubles E).card :=
    route_growth (d := d) h hd
  obtain ⟨hh,hd'⟩ := hg
  have hout : ∀ v : Defect (V d L), v.2 ∉ Q → (v ∈ D ↔ v ∈ E) := by
    rintro ⟨b,x⟩ hx
    change x ∉ Q at hx
    cases b <;>
      simp [D,E,FromZero.defects,emptySites,FixedU.doublons,
        h.1 x hx 0,h.1 x hx 1]
  have hnear : ∀ x ∈ Q, ∀ y ∈ Q, distance (d := d) x y ≤ r :=
    fun _ hx _ hy => local_distance (d := d) hs hx hy
  obtain ⟨F,hFE,hDB,hr⟩ := route_to_subset (D := D) (E := E)
    hnear hout (by omega) (by omega)
  let B := E \ F
  have hB : ∀ u ∈ B, u.2 ∈ Q := by
    intro u hu
    by_contra hq
    have huD := (hout u hq).mpr (Finset.mem_sdiff.mp hu).1
    exact Finset.disjoint_left.mp hDB huD hu
  have hlen : (D \ E).card ≤ 2*r := by
    have hsub : D \ E ⊆ (Finset.univ : Finset Bool) ×ˢ Q := by
      intro u hu
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra hq
      obtain ⟨huD,huE⟩ := Finset.mem_sdiff.mp hu
      exact huE ((hout u hq).mp huD)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool] at hc
    exact hc.trans (Nat.mul_le_mul_left 2 hs.1)
  have hc : (holes B).card = k ∧ (doubles B).card = k :=
    hr.remainder_counts hFE hh hd'
  have hempty (hk : k = 0) : B = ∅ := by
    have h₁ : holes B = ∅ := Finset.card_eq_zero.mp (hc.1.trans hk)
    have h₂ : doubles B = ∅ := Finset.card_eq_zero.mp (hc.2.trans hk)
    ext ⟨b,x⟩
    cases b
    · simpa [holes] using Finset.ext_iff.mp h₁ x
    · simpa [doubles] using Finset.ext_iff.mp h₂ x
  refine ⟨F,B,(D \ E).card,hlen,hr,(Finset.union_sdiff_of_subset hFE).symm,
    hB,Finset.sdiff_disjoint.symm,hDB,?_,?_⟩
  · by_cases hk : k = 0
    · exact Or.inl (hempty hk)
    have hp : 0 < (holes B).card := by
      rw [hc.1]
      exact Nat.pos_of_ne_zero hk
    have hsub : holes B ⊆ Q := by
      intro x hx
      exact hB (false,x) (Finset.mem_filter.mp hx).2
    exact Or.inr ⟨hDB,Finset.card_pos.mp hp,hc.1.trans hc.2.symm,
      (Finset.card_le_card hsub).trans hs.1,
      fun u hu v hv => hnear _ (hB u hu) _ (hB v hv)⟩
  · intro he
    apply hempty
    unfold k
    omega

end Match

end FromZero
