-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.EditCount
public import FromZero.FlatProfile
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {L r j : ℕ} [NeZero L] {s : Seeds (V d L)}
    {Q : Finset (V d L)} {B X Y : Config (V d L)} {f : Config (V d L) → Config (V d L)}
    {u : Defect (V d L)} {z : V d L} {κ C C₁ K Δ : ℝ}
    {H M δ : ℝ} {g : V d L → ℝ} {P T : Occupation d L} {q : Bool}
open HubbardCoexistence.Phys

lemma mark_eq_bare (s : Seeds (V d L)) (X : Config (V d L)) :
    markProb (law (d := d) s) X = markProb (bare (d := d)) X := by
  funext x
  exact mean_law_false_eq_bare _ _ _

lemma count_eq_bare (s : Seeds (V d L)) (X : Config (V d L)) (g : V d L → ℝ) :
    count (law (d := d) s) X g = count (bare (d := d)) X g := by
  rw [count,count,mark_eq_bare]

lemma cost_eq_bare (s : Seeds (V d L)) (X : Config (V d L)) (g : V d L → ℝ) :
    pathCost (law (d := d) s) X g = pathCost (bare (d := d)) X g := by
  simp only [pathCost,two,mean_law_false_eq_bare]

lemma countLaw_seed (s : Seeds (V d L)) (h : CountBound (bare (d := d)) (distance (d := d)) r C X) :
    CountBound (law (d := d) s) (distance (d := d)) r C X := by
  simpa only [CountBound,count_eq_bare,mark_eq_bare,variation,two,mean_law_false_eq_bare] using h

def CountControl (W : Weights (V d L)) (r : ℕ) (M : ℝ) :=
  ∀ (P : Occupation d L), allowed (defects (d := d) P) →
    ∀ Q : SetOfSites d L, Perturbation.Supported (d := d) r Q →
    ∀ q T, Clean.changes (d := d) Q q P T →
    ∀ g, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → (∀ x, g x ≤ 4 * W.seed.single x) →
    ∀ δ ∈ Set.Icc (0:ℝ) 1, onSupport Q g δ →
    withinCost W (distance (d := d)) r Q q (defects (d := d) P) M δ
      ((count (bare (d := d)) (defects (d := d) T) g -
        count (bare (d := d)) (defects (d := d) P) g)^2)

lemma sorted_control (hs : s.bounded)
    (hc : 0 < C) (hl : ∀ X, allowed X → CountBound (law (d := d) s) (distance (d := d)) r C X)
    (hk : 1 ≤ K) (ht : MotionComparison (law (d := d) s) (distance (d := d)) r K)
    (hh : 1 ≤ H) (hm : Transfers (law (d := d) s) (distance (d := d)) r κ H)
    (ha : allowed (defects (d := d) P) ∨ allowed (defects (d := d) T))
    (hQ : Perturbation.Supported (d := d) r Q) (he : Clean.changes (d := d) Q q P T)
    (hd : ((doublons (d := d) P) ∩ Q).card ≤ ((doublons (d := d) T) ∩ Q).card)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (hp : ∀ x, g x ≤ 4 * s.single x)
    (h₀ : δ ∈ Set.Icc (0:ℝ) 1) (hδ : onSupport Q g δ) :
    let D := countFactor K C H r
    let W := law (d := d) s
    let X := defects (d := d) P
    let Y := defects (d := d) T
    let l := (count (bare (d := d)) Y g - count (bare (d := d)) X g)^2
    withinCost W (distance (d := d)) r Q q X D δ l ∧
      withinCost W (distance (d := d)) r Q q Y D δ l := by
  obtain ⟨F,B,j,hj,hr,hE,hq,hy,_,hb,hc₀⟩ := route_exists hQ he.1 hd
  obtain ⟨f,hf⟩ := hr.track
  have hcard : (holes B).card = (doubles B).card := by
    rcases hb with he'|hb'
    · simp [he',Match.holes,doubles]
    exact hb'.2.2.1
  have ha' : allowed (defects (d := d) T) ↔ allowed (defects (d := d) P) := by
    rw [hE,allowed_union_balanced_iff hy hcard,hf.allowed_iff]
  have h := hf.edit_count (Clean.kernel_w s) hs distance_comm hc hl hk ht hh hm hj
    (ha.elim id ha'.mp) hg hp hδ hQ.1 h₀ hb hy hq (fun h' => hc₀ (he.2 h'))
  simpa only [hE,count_eq_bare] using h

theorem uniform_control (d : Dim) (r : ℕ) (hr : 3 ≤ r) {C₁ : ℝ} (hc : 0 < C₁) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ s : Seeds (V d L), ∀ κ,
      s.good d.toNat r (distance (d := d)) C₁ κ →
      CountControl (d := d) (law (d := d) s) r M := by
  obtain ⟨C,hC,hb⟩ := change_of_count d r hr
  obtain ⟨K,hK,ht⟩ := uniform_motion d r hc
  obtain ⟨H,hH,hm⟩ := transfers d r hc
  refine ⟨_,countFactor_pos hK hC hH r,?_⟩
  intro L inst s κ hs P ha Q hQ q T he g hg hp δ h₀ hδ
  have hl := fun X h => countLaw_seed s (hb L X h)
  have hn := ht L s κ hs
  have hu := hm L s κ hs
  rcases le_total ((doublons (d := d) P) ∩ Q).card ((doublons (d := d) T) ∩ Q).card with hd|hd
  · exact (sorted_control hs.1 hC hl hK hn hH hu (Or.inl ha) hQ he hd hg hp h₀ hδ).1
  rw [sub_sq_comm]
  exact (sorted_control hs.1 hC hl hK hn hH hu (Or.inr ha) hQ
    ((Clean.changes_swap Q q P T).mp he) hd hg hp h₀ hδ).2

end FromZero.Match
