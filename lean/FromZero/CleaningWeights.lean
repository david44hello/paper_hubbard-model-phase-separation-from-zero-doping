-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RemovalLaw
public import FromZero.RealHoles
public import FromZero.Price
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Clean
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Match
variable {d : Dim} {L h : ℕ} [NeZero L] {s : Seeds (V d L)} {ψ : Vec d L}

/-- Complete the law off the nonnegative-charge sectors by selecting
the empty set. This gives a partition of unity on the entire space. -/
def prob (s : Seeds (V d L)) (X : Occupation d L) (S : SetOfSites d L) :=
  if allowed (defects (d := d) X) then
    removeProb (law (d := d) s) (defects (d := d) X) S
  else ind (S = ∅)

def masked (s : Seeds (V d L)) (ψ : Vec d L) (S : SetOfSites d L) :=
  weighted (d := d) (fun X => Real.sqrt (prob (d := d) s X S)) ψ

lemma kernel_w (s : Seeds (V d L)) : ∀ x y, 0 < (law (d := d) s).w x y :=
  kernel_pos (n := d.toNat) (dist := distance (d := d)) distance_nonneg

lemma prob_nonneg (hs : s.bounded) (X : Occupation d L) (S : SetOfSites d L) :
    0 ≤ prob (d := d) s X S := by
  unfold prob
  split
  next h => exact removeProb_nonneg (kernel_w s) hs h S
  exact ind_nonnegative _

lemma prob_one (hs : s.bounded) (X : Occupation d L) :
    ∑ S, prob (d := d) s X S = 1 := by
  by_cases ha : allowed (defects (d := d) X)
  · simpa only [prob,ite_eq_left ha] using removeProb_total (kernel_w s) hs ha
  rw [Finset.sum_eq_single (∅ : SetOfSites d L)]
  · simp [prob,ha,ind]
  · exact fun _ _ h => by simp [prob,ha,ind,h]
  simp

lemma prob_supported (hs : s.bounded) {X : Occupation d L} {S : SetOfSites d L}
    (hp : prob (d := d) s X S ≠ 0) : S ⊆ doublons (d := d) X := by
  by_contra hn
  apply hp
  unfold prob
  split
  next h =>
    apply removeProb_supported (kernel_w s) hs h
    rwa [extract_doubles]
  have he : S ≠ ∅ := fun h => hn (h.symm ▸ Finset.empty_subset _)
  simp [ind,he]

lemma masked_supported (hs : s.bounded) (ψ : Vec d L) (S : SetOfSites d L)
    (X : Occupation d L) (hx : masked (d := d) s ψ S X ≠ 0) :
    S ⊆ doublons (d := d) X := by
  apply prob_supported (s := s) hs
  intro h
  apply hx
  simp [masked,weighted,h]

lemma masked_point (hs : s.bounded) (ψ : Vec d L) (S : SetOfSites d L) (X : Occupation d L) :
    ‖masked (d := d) s ψ S X‖^2 = prob (d := d) s X S * ‖ψ X‖^2 := by
  change ‖(Real.sqrt (prob (d := d) s X S) : ℂ) * ψ X‖ ^ 2 = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (prob_nonneg hs X S)]

theorem masked_mass (hs : s.bounded) (ψ : Vec d L) :
    ∑ S, ‖masked (d := d) s ψ S‖^2 = ‖ψ‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,masked_point hs]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,prob_one hs,one_mul]

theorem masked_gain (hs : s.bounded) (hh : h ≤ torusSites d L) (hψ : ψ ∈ sectorH d L h) :
    (∑ S : SetOfSites d L, (S.card:ℝ)*‖masked (d := d) s ψ S‖^2) =
      avg (d := d) ψ (fun X => stopped (law (d := d) s) (defects (d := d) X)) := by
  simp only [PiLp.norm_sq_eq_of_L2,masked_point hs,Finset.mul_sum,avg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hc : X.card = torusSites d L - h
  · have ha := (charge_allowed (d := d) hh hc).1
    rw [← removeProb_size (kernel_w s) hs ha,Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [prob,ite_eq_left ha]
    ring
  simp [hψ X hc]

end FromZero.Clean
