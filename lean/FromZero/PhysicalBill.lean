-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.EndpointBill
public import FromZero.PairToSite
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L r : ℕ} [NeZero L] {s : Seeds (V d L)}
    {X Y : Occupation d L} {κ K C : ℝ} {Q : SetOfSites d L} {q : Bool}

lemma ordered_pair (hs : s.bounded)
    (hc : 0 < C) (hl : ∀ X, allowed X → StepBound (law (d := d) s) (distance (d := d)) r κ C X)
    (hk : 1 ≤ K) (h : Transfers (law (d := d) s) (distance (d := d)) r κ K)
    (ha : allowed (defects (d := d) X) ∨ allowed (defects (d := d) Y))
    (hQ : Perturbation.Supported (d := d) r Q) (he : changes (d := d) Q q X Y)
    (hd : ((doublons (d := d) X) ∩ Q).card ≤ ((doublons (d := d) Y) ∩ Q).card) :
    let D := 2 * routeFactor K C r
    let b := fun Z => supportBill (law (d := d) s) (distance (d := d)) r κ D
      (defects (d := d) Z) Q q
    pairLoss (d := d) s X Y ≤ b X ∧ pairLoss (d := d) s X Y ≤ b Y := by
  obtain ⟨F,B,j,hj,hr,hE,hq,hy,_,hb,h₀⟩ := route_exists hQ he.1 hd
  obtain ⟨f,hf⟩ := hr.track
  have hcard : (holes B).card = (doubles B).card := by
    rcases hb with he'|hb'
    · simp [he',Match.holes,doubles]
    exact hb'.2.2.1
  have ha' : allowed (defects (d := d) Y) ↔ allowed (defects (d := d) X) := by
    rw [hE,allowed_union_balanced_iff hy hcard,hf.allowed_iff]
  have hx := ha.elim id ha'.mp
  have hz := ha'.mpr hx
  have hbill := hf.exit_bill (kernel_w s) hs distance_comm hc hl hk h hj hx hb hy hq
    (q := q) (fun h' => h₀ (he.2 h'))
  dsimp only [pairLoss]
  have eq {Z : Occupation d L} (ha : allowed (defects (d := d) Z)) :
      prob (d := d) s Z = removeProb (law (d := d) s) (defects (d := d) Z) := by
    funext S
    exact ite_eq_left ha
  rw [eq hx,eq hz,hE]
  exact hbill

theorem physical_pair (hs : s.bounded)
    (hc : 0 < C) (hl : ∀ X, allowed X → StepBound (law (d := d) s) (distance (d := d)) r κ C X)
    (hk : 1 ≤ K) (h : Transfers (law (d := d) s) (distance (d := d)) r κ K)
    (ha : allowed (defects (d := d) X)) :
    let D := 2 * routeFactor K C r
    let T := defects (d := d) X
    let W := law (d := d) s
    pairBound (d := d) s X r (fixedBill W κ D T) (extraBill W (distance (d := d)) r D T) := by
  intro D T W Q hQ q Y he
  rcases le_total ((doublons (d := d) X) ∩ Q).card ((doublons (d := d) Y) ∩ Q).card with hd|hd
  · exact (ordered_pair hs hc hl hk h (Or.inl ha) hQ he hd).1
  rw [pairLoss_symm]
  exact (ordered_pair hs hc hl hk h (Or.inr ha) hQ ((changes_swap Q q X Y).mp he) hd).2

end FromZero.Clean
